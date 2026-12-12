import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Group
import Mathlib.Algebra.Ring.Parity

namespace OMA.OddSimple_1000_10000_H1

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  let _ : Fintype K := Fintype.ofFinite K
  let inc : H → K := fun x => ⟨x.1, hle x.2⟩
  have hinc_inj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  let _ : Fintype H := Fintype.ofFinite H
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinc_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have hxy : y.1 = x := congrArg Subtype.val hy
  exact hxy ▸ y.2

lemma card_subgroupOf_eq {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card (A.subgroupOf B) = Nat.card A :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_dvd_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A ∣ Nat.card B := by
  rw [← card_subgroupOf_eq h]
  exact (A.subgroupOf B).card_subgroup_dvd_card

lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ} {P A B : Subgroup G}
    (hP : IsPGroup p P) (hAP : A ≤ P) (_hAB : A ≤ B) :
    IsPGroup p (A.subgroupOf B) := by
  intro x
  obtain ⟨k, hk⟩ := hP ⟨x.1.1, hAP x.2⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (Subtype.val : P → G) hk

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
  exact Subgroup.mem_center_iff.mp (by rw [htop]; trivial) a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := by rw [htop]; trivial
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  let m := H.index
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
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
  let φ_alt : S →* alternatingGroup (Fin m) :=
    { toFun := fun x => ⟨φ x, hmem_alt x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b) }
  have hφ_alt_inj : Function.Injective φ_alt := fun a b h => hφ_inj (congrArg Subtype.val h)
  have hS_eq : Nat.card S = Nat.card φ_alt.range := Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : Nat.card (Equiv.Perm (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ hφ_inj).trans hperm_le1
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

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
    hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
  have hcardP : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
  have hP_gt1 : 1 < Nat.card P := by
    rw [hcardP]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (Nat.card S).factorization p := Nat.pow_lt_pow_right hp.one_lt hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change Nat.card P.toSubgroup > 1 at hP_gt1
    rw [hbot, Subgroup.card_bot] at hP_gt1; omega
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_pow : Nat.card S = p ^ (Nat.card S).factorization p := by
    change Nat.card P.toSubgroup = _ at hcardP
    rw [htop, Subgroup.card_top] at hcardP; exact hcardP
  exact not_card_prime_pow hnc p _ hp hS_pow

lemma sylow_card_of_eq_pow_mul {G : Type*} [Group G] [Finite G]
    (p k m : ℕ) (hp : p.Prime) (hm_pos : 0 < m) (hndvd : ¬ p ∣ m)
    (hcard : Nat.card G = p ^ k * m) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p G, Nat.card P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro P
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_pos hp.pos k).ne' hm_pos.ne',
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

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
  have hS_pow : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact not_card_prime_pow hnc p _ hp hS_pow

/-- Standard Sylow + `2*|S| ∣ n_p!` filter: if no `d > 1` dividing `m` with `d % p = 1`
satisfies `2 * (p ^ k * m) ∣ d!`, then `|S| ≠ p ^ k * m`. -/
lemma not_card_eq_pow_mul_no_valid_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hno : ∀ d : Fin (m + 1), 1 < d.val → d.val ∣ m → d.val % p = 1 →
      ¬ (2 * (p ^ k * m) ∣ d.val.factorial))
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = Nat.card (Sylow p S) := (Sylow.card_eq_index_normalizer P).symm
  have hN_ne_top : N ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hdvd_fact
  exact hno ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ (by dsimp; omega) hdvd hmod hdvd_fact

/-- Core Burnside-fixed-point structure for `k ∈ {1, 2}`: for `P : Sylow p S`, `N = N_S(P)`,
and `C_N = (C_S(P)).subgroupOf N`, the quotient index `r_idx = [N : C_N]` satisfies `1 < r_idx`,
`r_idx ∣ m / n_p`, `Nat.card N = r_idx * Nat.card C_N`, and every prime `q ∣ r_idx` divides `p^k - 1`. -/
lemma sylow_index_centralizer_primes_dvd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) :
    let d := Nat.card (Sylow p S)
    let N := Subgroup.normalizer (P : Set S)
    let C_N := (Subgroup.centralizer (P : Set S)).subgroupOf N
    ∃ r_idx : ℕ, 1 < r_idx ∧ r_idx ∣ (m / d) ∧
      Nat.card N = p ^ k * (m / d) ∧
      Nat.card N = r_idx * Nat.card C_N ∧
      (∀ q : ℕ, q.Prime → q ∣ r_idx → q ∣ p ^ k - 1) := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by rcases hk12 with rfl | rfl <;> decide)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hP_gt1 : 1 < Nat.card P := by
    rw [hP_card]
    rcases hk12 with rfl | rfl
    · rw [pow_one]; exact hp.one_lt
    · calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
  have hP_comm : ∀ a b : P.toSubgroup, a * b = b * a := by
    rcases hk12 with rfl | rfl
    · rw [pow_one] at hP_card
      have hc := isCyclic_of_prime_card hP_card
      obtain ⟨g, hg⟩ := hc.exists_generator
      intro a b
      obtain ⟨na, rfl⟩ := hg a
      obtain ⟨nb, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]
    · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card).is_comm.comm
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  let d := Nat.card (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hN_card : Nat.card N = p ^ k * (m / d) := by
    have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, ← hm_eq] at hmul
    have h1 : d * Nat.card N = d * (p ^ k * (m / d)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  let C_N : Subgroup N := (Subgroup.centralizer (P : Set S)).subgroupOf N
  have hP_le_CN : P.toSubgroup.subgroupOf N ≤ C_N := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (hP_comm ⟨y, hy⟩ ⟨x.1, hx⟩)
  let P_non1 := {u : P.toSubgroup // u.1 ≠ 1}
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  have hcard_Pnon1 : Nat.card P_non1 = p ^ k - 1 := by
    rw [Nat.card_eq_fintype_card]
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : P.toSubgroup => u.1 = 1))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = p ^ k from hP_card] at hsum
    have hone : Nat.card {u : P.toSubgroup // u.1 = 1} = 1 :=
      @Nat.card_unique _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card P_non1 = p ^ k at hsum
    omega
  let conjPerm : N →* Equiv.Perm P_non1 :=
    { toFun := fun g =>
        { toFun := fun u =>
            ⟨⟨g.1 * u.1.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 u.1.1).mp u.1.2⟩,
              fun h1 => u.2 (by
                have := congrArg (fun z : S => g.1⁻¹ * z * g.1) h1
                dsimp at this; group at this; exact this)⟩
          invFun := fun u =>
            ⟨⟨g.1⁻¹ * u.1.1 * g.1, by
                have hm := (Subgroup.mem_normalizer_iff.mp (N.inv_mem g.2) u.1.1).mp u.1.2
                simpa using hm⟩,
              fun h1 => u.2 (by
                have := congrArg (fun z : S => g.1 * z * g.1⁻¹) h1
                dsimp at this; group at this; exact this)⟩
          left_inv := fun u => by apply Subtype.ext; apply Subtype.ext; dsimp; group
          right_inv := fun u => by apply Subtype.ext; apply Subtype.ext; dsimp; group }
      map_one' := by ext; dsimp; group
      map_mul' := fun a b => by ext; dsimp; group }
  have hker_eq : conjPerm.ker = C_N := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro hg
      refine Subgroup.mem_centralizer_iff.mpr fun u hu => ?_
      by_cases hu1 : u = 1
      · subst hu1; group
      · have hfix := congrArg (fun π : Equiv.Perm P_non1 => (π ⟨⟨u, hu⟩, hu1⟩).1.1) hg
        dsimp [conjPerm] at hfix
        calc u * g.1 = g.1 * u * g.1⁻¹ * g.1 := by rw [hfix]
          _ = g.1 * u := by group
    · intro hg
      ext u
      dsimp [conjPerm]
      have hc : u.1.1 * g.1 = g.1 * u.1.1 := Subgroup.mem_centralizer_iff.mp hg u.1.1 u.1.2
      calc g.1 * u.1.1 * g.1⁻¹ = u.1.1 * g.1 * g.1⁻¹ := by rw [hc]
        _ = u.1.1 := by group
  let R := conjPerm.range
  have hquot : Nat.card (N ⧸ conjPerm.ker) = Nat.card R :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange conjPerm).toEquiv
  have hmul_N := Subgroup.card_eq_card_quotient_mul_card_subgroup conjPerm.ker
  rw [hquot, hker_eq] at hmul_N
  have hR_dvd_md : Nat.card R ∣ m / d := by
    have hmul_N' := hmul_N
    rw [hN_card] at hmul_N'
    have hpk_dvd_CN : p ^ k ∣ Nat.card C_N := by
      have hPN_card : Nat.card (P.toSubgroup.subgroupOf N) = p ^ k :=
        (card_subgroupOf_eq P.le_normalizer).trans hP_card
      exact hPN_card ▸ card_dvd_of_le hP_le_CN
    obtain ⟨c_cn, hcn⟩ := hpk_dvd_CN
    refine ⟨c_cn, ?_⟩
    have h1 : p ^ k * (m / d) = p ^ k * (Nat.card R * c_cn) := by
      rw [hmul_N', hcn]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
  have hR_gt1 : 1 < Nat.card R := by
    by_contra hle1
    have hc1 : Nat.card R = 1 := le_antisymm (by omega) Nat.card_pos
    have hR_bot : R = ⊥ := Subgroup.card_eq_one.mp hc1
    have hNP : N ≤ Subgroup.centralizer (P : Set S) := by
      intro g hg
      have hmem : conjPerm ⟨g, hg⟩ ∈ R := ⟨⟨g, hg⟩, rfl⟩
      rw [hR_bot, Subgroup.mem_bot] at hmem
      have hker : (⟨g, hg⟩ : N) ∈ C_N := hker_eq ▸ MonoidHom.mem_ker.mpr hmem
      exact hker
    exact false_of_normalizer_le_centralizer hnc hp P hP_gt1 hNP
  refine ⟨Nat.card R, hR_gt1, hR_dvd_md, hN_card, hmul_N, fun q hq_prime hq_dvd_R => ?_⟩
  have hq_dvd_md : q ∣ m / d := dvd_trans hq_dvd_R hR_dvd_md
  have hq_ne_p : q ≠ p := by
    intro hqp
    rw [hqp] at hq_dvd_md
    exact hpm (dvd_trans hq_dvd_md (Nat.div_dvd_of_dvd hdvd))
  let _ : Fintype R := Fintype.ofFinite R
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_dvd_Rfin : q ∣ Fintype.card R := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card q hq_dvd_Rfin
  obtain ⟨g, hg_σ⟩ := σ.2
  let Tq : Subgroup (Equiv.Perm P_non1) := Subgroup.zpowers σ.1
  have hord_σ1 : orderOf σ.1 = q :=
    (orderOf_injective R.subtype Subtype.val_injective σ).trans hσ_ord
  have hTq_pg : IsPGroup q Tq :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hord_σ1])
  have hmod_fix : Nat.card P_non1 ≡ Nat.card (MulAction.fixedPoints Tq P_non1) [MOD q] :=
    hTq_pg.card_modEq_card_fixedPoints P_non1
  let Fix_P : Subgroup P.toSubgroup :=
    { carrier := {u : P.toSubgroup | g.1 * u.1 * g.1⁻¹ = u.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change g.1 * (a.1 * b.1) * g.1⁻¹ = a.1 * b.1
        calc g.1 * (a.1 * b.1) * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹) * (g.1 * b.1 * g.1⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha, hb]
      inv_mem' := fun {a} ha => by
        change g.1 * a.1⁻¹ * g.1⁻¹ = a.1⁻¹
        calc g.1 * a.1⁻¹ * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹)⁻¹ := by group
          _ = a.1⁻¹ := by rw [ha] }
  have hfix_set_eq : MulAction.fixedPoints Tq P_non1 = {u : P_non1 | u.1 ∈ Fix_P} := by
    ext u; constructor
    · intro hu
      have h1 := hu ⟨σ.1, Subgroup.mem_zpowers σ.1⟩
      change σ.1 u = u at h1
      rw [← hg_σ] at h1
      exact congrArg (fun v : P_non1 => v.1.1) h1
    · intro hu ⟨π, hπ⟩
      change π u = u
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hπ
      clear hπ
      have h1 : σ.1 u = u := by
        rw [← hg_σ]; apply Subtype.ext; apply Subtype.ext; exact hu
      induction n with
      | zero => simp
      | succ n' ih =>
        change (σ.1 ^ ((n' : ℤ) + 1)) u = u
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih]
      | pred n' ih =>
        have hinv : σ.1⁻¹ u = u := by
          have := congrArg (fun x => (σ.1⁻¹ : Equiv.Perm P_non1) x) h1
          simpa using this.symm
        change (σ.1 ^ (-(n' : ℤ) - 1)) u = u
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
  have hcard_Fix_non1 : Nat.card {u : P_non1 // u.1 ∈ Fix_P} = Nat.card Fix_P - 1 := by
    let e : {u : P_non1 // u.1 ∈ Fix_P} ≃ {v : Fix_P // v.1.1 ≠ 1} :=
      { toFun := fun ⟨⟨u, hu1⟩, huf⟩ => ⟨⟨u, huf⟩, hu1⟩
        invFun := fun ⟨⟨u, huf⟩, hu1⟩ => ⟨⟨u, hu1⟩, huf⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    let _ : Fintype Fix_P := Fintype.ofFinite Fix_P
    rw [Nat.card_eq_fintype_card]
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun v : Fix_P => v.1.1 = 1))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hsum
    have hone : Nat.card {v : Fix_P // v.1.1 = 1} = 1 :=
      @Nat.card_unique _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨⟨_, _⟩, _⟩, hx⟩ ⟨⟨⟨_, _⟩, _⟩, hy⟩ =>
        Subtype.ext (Subtype.ext (Subtype.ext (hx.trans hy.symm)))⟩
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card {v : Fix_P // v.1.1 ≠ 1} = Nat.card Fix_P at hsum
    omega
  rw [hcard_Pnon1, hfix_set_eq] at hmod_fix
  change p ^ k - 1 ≡ Nat.card {u : P_non1 // u.1 ∈ Fix_P} [MOD q] at hmod_fix
  rw [hcard_Fix_non1] at hmod_fix
  have hFix_dvd : Nat.card Fix_P ∣ p ^ k := by
    have hd := Fix_P.card_subgroup_dvd_card
    rwa [show Nat.card P.toSubgroup = p ^ k from hP_card] at hd
  have hFix_ne_pk : Nat.card Fix_P ≠ p ^ k := by
    intro hpk
    have hFix_top : Fix_P = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, show Nat.card P.toSubgroup = p ^ k from hP_card]; exact hpk)
    have hσ1 : σ.1 = 1 := by
      rw [← hg_σ]; ext u
      have hu : u.1 ∈ Fix_P := by rw [hFix_top]; trivial
      exact hu
    rw [hσ1, orderOf_one] at hord_σ1
    exact absurd hord_σ1 hq_prime.ne_one.symm
  obtain ⟨j, hj_le, hFix_pj⟩ := (Nat.dvd_prime_pow hp).mp hFix_dvd
  have hj_lt : j < k := lt_of_le_of_ne hj_le (fun hjk => hFix_ne_pk (hjk ▸ hFix_pj))
  rcases hk12 with rfl | rfl
  · have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hFix_pj
    rw [hFix_pj, Nat.sub_self] at hmod_fix
    exact Nat.modEq_zero_iff_dvd.mp hmod_fix
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [pow_zero] at hFix_pj
      rw [hFix_pj, Nat.sub_self] at hmod_fix
      exact Nat.modEq_zero_iff_dvd.mp hmod_fix
    · rw [pow_one] at hFix_pj
      rw [hFix_pj] at hmod_fix
      have hle_sub : p - 1 ≤ p ^ 2 - 1 :=
        Nat.sub_le_sub_right (Nat.le_self_pow (by decide) p) 1
      have hdvd_diff : q ∣ (p ^ 2 - 1) - (p - 1) :=
        (Nat.modEq_iff_dvd' hle_sub).mp hmod_fix.symm
      have hdiff_eq : (p ^ 2 - 1) - (p - 1) = p * (p - 1) := by
        rcases p with _ | p'
        · exact absurd hp Nat.not_prime_zero
        · have hsq : (p' + 1) ^ 2 = p' * p' + 2 * p' + 1 := by ring
          rw [hsq, Nat.add_sub_cancel, Nat.add_sub_cancel]
          have hsub : p' * p' + 2 * p' - p' = p' * p' + p' := by omega
          rw [hsub]; ring
      rw [hdiff_eq] at hdvd_diff
      rcases hq_prime.dvd_mul.mp hdvd_diff with hqp | hqp1
      · exact absurd ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq_prime.ne_one) hq_ne_p
      · have hmul_sq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          rcases p with _ | p'
          · exact absurd hp Nat.not_prime_zero
          · have hsq : (p' + 1) ^ 2 = p' * (p' + 2) + 1 := by ring
            rw [hsq, Nat.add_sub_cancel, Nat.add_sub_cancel]
        rw [hmul_sq]
        exact dvd_mul_of_dvd_left hqp1 (p + 1)

lemma sylow_not_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) :
    Nat.gcd (p ^ k - 1) (m / Nat.card (Sylow p S)) ≠ 1 := by
  let _ : Finite (Sylow p S) := finite_sylow S p
  let P : Sylow p S := Classical.arbitrary _
  obtain ⟨r_idx, hr_gt1, hr_dvd_md, _, _, hr_primes⟩ :=
    sylow_index_centralizer_primes_dvd hnc p k m hp hk12 hm0 hpm hcard P
  intro hgcd1
  let q := r_idx.minFac
  have hq : q.Prime := Nat.minFac_prime hr_gt1.ne'
  have hqr : q ∣ r_idx := Nat.minFac_dvd r_idx
  have hq_gcd : q ∣ Nat.gcd (p ^ k - 1) (m / Nat.card (Sylow p S)) :=
    Nat.dvd_gcd (hr_primes q hq hqr) (dvd_trans hqr hr_dvd_md)
  rw [hgcd1] at hq_gcd
  exact hq.not_dvd_one hq_gcd

lemma not_card_eq_prime_or_sq_mul_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk12 : k = 1 ∨ k = 2)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcop : ∀ d : Fin (m + 1), 1 < d.val → d.val ∣ m → d.val % p = 1 →
      2 * (p ^ k * m) ∣ d.val.factorial → Nat.gcd (p ^ k - 1) (m / d.val) = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by rcases hk12 with rfl | rfl <;> decide)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  let d := Nat.card (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : d ≤ m := Nat.le_of_dvd hm0 hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hN_ne_top : N ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hdvd_fact
  exact sylow_not_coprime_aut hnc p k m hp hk12 hm0 hpm hcard
    (hcop ⟨d, Nat.lt_succ_of_le hle⟩ (by dsimp; omega) hdvd hmod hdvd_fact)

/-- Upgraded Frobenius Sylow Intersection Congruence (`n_p ≡ 1 (mod p^2)` with strict `1 < r < d`
and `k = 2` Burnside coprime-automorphism pre-filter): -/
lemma not_card_eq_pow_mul_frobenius_strict {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk2 : 2 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hfrob : ∀ d : ℕ, d ∣ m → 1 < d → d % p = 1 →
      2 * (p ^ k * m) ∣ d.factorial →
      (k = 2 → Nat.gcd (p ^ 2 - 1) (m / d) ≠ 1) →
      (d - 1) % (p ^ 2) ≠ 0 ∧
      ∀ c : ℕ, c ∣ m → 1 < c → c < m → 2 * (p ^ k * m) ∣ (m / c).factorial →
        ∀ r : ℕ, r ∣ c → 1 < r → r < d → r % p ≠ 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  have hP_card : ∀ P : Sylow p S, Nat.card P = p ^ k :=
    sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard
  let P₀ : Sylow p S := Classical.arbitrary _
  have hidx : P₀.toSubgroup.index = m := by
    have hmul := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hmul
    rw [hP_card P₀, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  let d := Nat.card (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P₀
  have hmod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : d ≤ m := Nat.le_of_dvd hm0 hdvd
  let N₀ := Subgroup.normalizer (P₀ : Set S)
  have hN0_idx : N₀.index = d := (Sylow.card_eq_index_normalizer P₀).symm
  have hN0_ne_top : N₀ ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN0_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N₀ hN0_ne_top
  rw [hcard, hN0_idx] at hdvd_fact
  have hk2_cop : k = 2 → Nat.gcd (p ^ 2 - 1) (m / d) ≠ 1 := by
    rintro rfl
    exact sylow_not_coprime_aut hnc p 2 m hp (Or.inr rfl) hm0 hpm hcard
  obtain ⟨hnot_mod_sq, hno_proper_c⟩ :=
    hfrob d hdvd (by omega) hmod hdvd_fact hk2_cop
  -- Conjugation action of `P₀.toSubgroup` on `Compl := {Q : Sylow p S // Q ≠ P₀}` (`d - 1` elements)
  let Compl := {Q : Sylow p S // Q ≠ P₀}
  have hcard_Compl : Fintype.card Compl = d - 1 := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun Q : Sylow p S => Q = P₀))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hsum
    have hone : Nat.card {Q : Sylow p S // Q = P₀} = 1 :=
      @Nat.card_unique _ ⟨⟨P₀, rfl⟩⟩ ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => Subtype.ext (hx.trans hy.symm)⟩
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card Compl = d at hsum
    omega
  let actP0 : MulAction P₀.toSubgroup Compl :=
    { smul := fun g q => ⟨g.1 • q.1, fun heq => q.2 (by
        have h1 : g.1⁻¹ • (g.1 • q.1) = g.1⁻¹ • P₀ := congrArg (g.1⁻¹ • ·) heq
        rw [inv_smul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem g.2))] at h1
        exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul S q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.1 b.1 q.1) }
  let _ : MulAction P₀.toSubgroup Compl := actP0
  -- Orbit decomposition of `Compl` under `P₀.toSubgroup`: cannot have `p ^ 2` dividing every orbit size!
  let OrbQuot := Quotient (MulAction.orbitRel P₀.toSubgroup Compl)
  let _ : Fintype OrbQuot := Fintype.ofFinite OrbQuot
  obtain ⟨q₀, hnot_p2_orb⟩ : ∃ q₀ : Compl, ¬ (p ^ 2 ∣ Fintype.card (MulAction.orbit P₀.toSubgroup q₀)) := by
    by_contra! hall_p2
    let eSig : (Σ o : OrbQuot, {q : Compl // Quotient.mk _ q = o}) ≃ Compl :=
      Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel P₀.toSubgroup Compl))
    have hsum_eq : Fintype.card Compl = ∑ o : OrbQuot, Fintype.card {q : Compl // Quotient.mk _ q = o} := by
      rw [← Fintype.card_congr eSig, Fintype.card_sigma]
    have hp2_fib : ∀ o : OrbQuot, p ^ 2 ∣ Fintype.card {q : Compl // Quotient.mk _ q = o} := fun o => by
      obtain ⟨q, rfl⟩ := Quotient.exists_rep o
      have hset : {x : Compl | Quotient.mk (MulAction.orbitRel P₀.toSubgroup Compl) x = Quotient.mk _ q} =
          MulAction.orbit P₀.toSubgroup q := by
        ext x; exact Quotient.eq
      have heq_card : Fintype.card {x : Compl // Quotient.mk _ x = Quotient.mk _ q} =
          Fintype.card (MulAction.orbit P₀.toSubgroup q) :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp hset x)
      rw [heq_card]
      exact hall_p2 q
    have hp2_sum : p ^ 2 ∣ Fintype.card Compl := by
      rw [hsum_eq]; exact Finset.dvd_sum fun o _ => hp2_fib o
    rw [hcard_Compl] at hp2_sum
    exact hnot_mod_sq (Nat.mod_eq_zero_of_dvd hp2_sum)
  let Q : Sylow p S := q₀.1
  have hQ_ne : Q ≠ P₀ := q₀.2
  -- Show `P₀.toSubgroup ⊓ Subgroup.normalizer (Q : Set S) = P₀.toSubgroup ⊓ Q.toSubgroup`
  let N_Q := Subgroup.normalizer (Q : Set S)
  have hstab_eq_inf : (P₀.toSubgroup ⊓ N_Q : Subgroup S) = P₀.toSubgroup ⊓ Q.toSubgroup := by
    apply le_antisymm
    · intro x hx
      refine ⟨hx.1, ?_⟩
      let Q_NQ : Subgroup N_Q := Q.toSubgroup.subgroupOf N_Q
      have hQNQ_norm : Q_NQ.Normal := Subgroup.normal_in_normalizer
      have hQNQ_card : Nat.card Q_NQ = p ^ k := (card_subgroupOf_eq Q.le_normalizer).trans (hP_card Q)
      have hQNQ_pg : IsPGroup p Q_NQ := isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl Q.le_normalizer
      obtain ⟨R₀, hQ_le_R0⟩ := hQNQ_pg.exists_le_sylow
      have hR0_dvd_pk : Nat.card R₀.toSubgroup ∣ p ^ k := by
        obtain ⟨P_ext, hle_ext⟩ := (R₀.isPGroup'.map N_Q.subtype).exists_le_sylow
        have hcm : Nat.card (R₀.toSubgroup.map N_Q.subtype) = Nat.card R₀.toSubgroup :=
          Subgroup.card_map_of_injective N_Q.subtype_injective
        rw [← hcm]; exact (hP_card P_ext) ▸ card_dvd_of_le hle_ext
      have hR0_card : Nat.card R₀.toSubgroup = p ^ k :=
        Nat.dvd_antisymm hR0_dvd_pk (hQNQ_card ▸ card_dvd_of_le hQ_le_R0)
      have hQ_eq_R0 : Q_NQ = R₀.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hQ_le_R0 (hQNQ_card.trans hR0_card.symm)
      have hR0_norm : R₀.toSubgroup.Normal := hQ_eq_R0 ▸ hQNQ_norm
      have hPNQ_pg : IsPGroup p ((P₀.toSubgroup ⊓ N_Q).subgroupOf N_Q) :=
        isPGroup_subgroupOf_of_le P₀.isPGroup' inf_le_left inf_le_right
      obtain ⟨R₁, hle_R1⟩ := hPNQ_pg.exists_le_sylow
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N_Q R₀ R₁
      have hx_gR0 : (⟨x, hx.2⟩ : N_Q) ∈ (g • R₀).toSubgroup := hle_R1 hx
      obtain ⟨y, hy, hyx⟩ := hx_gR0
      have hg_mem : g * y * g⁻¹ ∈ R₀.toSubgroup := hR0_norm.conj_mem y hy g
      have heq_gy : g * y * g⁻¹ = ⟨x, hx.2⟩ := by
        simpa [MulAut.conj_apply] using hyx
      rw [heq_gy, ← hQ_eq_R0] at hg_mem
      exact hg_mem
    · exact inf_le_inf_left P₀.toSubgroup Q.le_normalizer
  -- Orbit-stabilizer gives `Fintype.card (orbit P₀ q₀) = ((P₀ ⊓ Q).subgroupOf P₀).index`!
  let Stab := MulAction.stabilizer P₀.toSubgroup q₀
  have hStab_eq : Stab = (P₀.toSubgroup ⊓ Q.toSubgroup).subgroupOf P₀.toSubgroup := by
    ext g
    change g • q₀ = q₀ ↔ g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ Q.toSubgroup
    rw [Subtype.ext_iff]
    change g.1 • Q = Q ↔ _
    rw [Sylow.smul_eq_iff_mem_normalizer]
    have hmem : (g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ N_Q) ↔ (g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ Q.toSubgroup) :=
      SetLike.ext_iff.mp hstab_eq_inf g.1
    exact ⟨fun hg => (hmem.mp ⟨g.2, hg⟩), fun hg => (hmem.mpr hg).2⟩
  have horb_card : Fintype.card (MulAction.orbit P₀.toSubgroup q₀) = Stab.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P₀.toSubgroup q₀)
  have hStab_idx_dvd : Stab.index ∣ p ^ k := by
    have hm_s := Stab.index_mul_card
    rw [show Nat.card P₀.toSubgroup = p ^ k from hP_card P₀] at hm_s
    exact ⟨Nat.card Stab, hm_s.symm⟩
  obtain ⟨j, hj_le, hStab_pj⟩ := (Nat.dvd_prime_pow hp).mp hStab_idx_dvd
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    rw [hj0, pow_zero] at hStab_pj
    have hStab_top : Stab = ⊤ := Subgroup.index_eq_one.mp hStab_pj
    have hP0_le_Q : P₀.toSubgroup ≤ Q.toSubgroup := fun x hx => by
      have hm_top : (⟨x, hx⟩ : P₀.toSubgroup) ∈ Stab := by rw [hStab_top]; trivial
      rw [hStab_eq] at hm_top
      exact hm_top.2
    exact hQ_ne (Sylow.ext (subgroup_eq_of_le_of_card_eq hP0_le_Q ((hP_card P₀).trans (hP_card Q).symm))).symm
  have hj_lt2 : j < 2 := by
    by_contra hge2_j
    apply hnot_p2_orb
    rw [horb_card, hStab_pj]
    exact Nat.pow_dvd_pow p (by omega)
  have hj1 : j = 1 := by omega
  rw [hj1, pow_one] at hStab_pj
  -- Hence `D := P₀ ⊓ Q` has `Nat.card D = p ^ (k - 1)`, index `p` in both `P₀` and `Q`, hence normal in both!
  let D : Subgroup S := P₀.toSubgroup ⊓ Q.toSubgroup
  have hD_card : Nat.card D = p ^ (k - 1) := by
    have hm_s := Stab.index_mul_card
    rw [hStab_pj, hStab_eq, card_subgroupOf_eq inf_le_left, show Nat.card P₀.toSubgroup = p ^ k from hP_card P₀] at hm_s
    have hpk_split : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    rw [hpk_split] at hm_s
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm_s
  have hnorm_of_max_p : ∀ R : Sylow p S, D ≤ R.toSubgroup → R.toSubgroup ≤ Subgroup.normalizer (D : Set S) := by
    intro R hDR
    have : Group.IsNilpotent R.toSubgroup := R.isPGroup'.isNilpotent
    have hnc_R := Group.normalizerCondition_of_isNilpotent (G := R.toSubgroup)
    rw [normalizerCondition_iff_only_full_group_self_normalizing] at hnc_R
    let D_R : Subgroup R.toSubgroup := D.subgroupOf R.toSubgroup
    have hDR_card : Nat.card D_R = p ^ (k - 1) := (card_subgroupOf_eq hDR).trans hD_card
    have hDR_ne_top : D_R ≠ ⊤ := by
      intro ht
      rw [ht, Subgroup.card_top, show Nat.card R.toSubgroup = p ^ k from hP_card R] at hDR_card
      have hlt_pow : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hlt_norm : D_R < Subgroup.normalizer (D_R : Set R.toSubgroup) :=
      lt_of_le_of_ne D_R.le_normalizer (fun heq => hDR_ne_top (hnc_R D_R heq.symm))
    let N_DR := Subgroup.normalizer (D_R : Set R.toSubgroup)
    have hNDR_dvd : Nat.card N_DR ∣ p ^ k := by
      have hd := N_DR.card_subgroup_dvd_card
      rwa [show Nat.card R.toSubgroup = p ^ k from hP_card R] at hd
    have hDR_dvd_NDR : p ^ (k - 1) ∣ Nat.card N_DR := hDR_card ▸ card_dvd_of_le D_R.le_normalizer
    have hNDR_gt : p ^ (k - 1) < Nat.card N_DR := by
      by_contra hle_c
      have heq_c : Nat.card D_R = Nat.card N_DR :=
        le_antisymm (hDR_card ▸ Nat.le_of_dvd Nat.card_pos hDR_dvd_NDR) (by omega)
      exact hlt_norm.ne (subgroup_eq_of_le_of_card_eq D_R.le_normalizer heq_c)
    obtain ⟨t, ht_le, hNDR_pt⟩ := (Nat.dvd_prime_pow hp).mp hNDR_dvd
    have ht_eq_k : t = k := by
      by_contra hne_k
      have ht_le1 : t ≤ k - 1 := by omega
      have := hNDR_pt ▸ Nat.pow_le_pow_right hp.pos ht_le1
      omega
    rw [ht_eq_k] at hNDR_pt
    have hNDR_top : N_DR = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, show Nat.card R.toSubgroup = p ^ k from hP_card R]; exact hNDR_pt)
    intro r hr
    have hr_norm : (⟨r, hr⟩ : R.toSubgroup) ∈ N_DR := by rw [hNDR_top]; trivial
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · exact (Subgroup.mem_normalizer_iff.mp hr_norm ⟨s, hDR hs⟩).mp hs
    · have hrs : r * s * r⁻¹ ∈ R.toSubgroup := hDR hs
      have hs_R : s ∈ R.toSubgroup := by
        have h1 := R.toSubgroup.mul_mem (R.toSubgroup.mul_mem (R.toSubgroup.inv_mem hr) hrs) hr
        have heq : r⁻¹ * (r * s * r⁻¹) * r = s := by group
        rwa [heq] at h1
      exact (Subgroup.mem_normalizer_iff.mp hr_norm ⟨s, hs_R⟩).mpr hs
  let N := Subgroup.normalizer (D : Set S)
  have hP0_le_N : P₀.toSubgroup ≤ N := hnorm_of_max_p P₀ inf_le_left
  have hQ_le_N : Q.toSubgroup ≤ N := hnorm_of_max_p Q inf_le_right
  have hD_gt1 : 1 < Nat.card D := by
    rw [hD_card]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (k - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hDtop
    · rw [hbot, Subgroup.card_bot] at hD_gt1; omega
    · rw [hDtop, Subgroup.card_top, hcard] at hD_card
      have hlt_pk : p ^ (k - 1) < p ^ k * m := by
        calc p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
          _ ≤ p ^ k * m := Nat.le_mul_of_pos_right _ hm0
      omega
  have hpk_dvd_N : p ^ k ∣ Nat.card N := (hP_card P₀) ▸ card_dvd_of_le hP0_le_N
  obtain ⟨c, hN_card_c⟩ := hpk_dvd_N
  have hc_dvd_m : c ∣ m := by
    obtain ⟨idxN, hmulN⟩ := N.card_subgroup_dvd_card
    rw [hcard, hN_card_c] at hmulN
    refine ⟨idxN, ?_⟩
    have h1 : p ^ k * m = p ^ k * (c * idxN) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
  have hN_idx_eq : N.index = m / c := by
    have hm_n := N.index_mul_card
    rw [hN_card_c, hcard] at hm_n
    have hc_pos : 0 < c := by
      have hpN : 0 < Nat.card N := Nat.card_pos
      rw [hN_card_c] at hpN
      exact Nat.pos_of_mul_pos_left hpN
    have hm_c : m = c * (m / c) := (Nat.mul_div_cancel' hc_dvd_m).symm
    have h1 : (p ^ k * c) * N.index = (p ^ k * c) * (m / c) := by
      calc (p ^ k * c) * N.index = N.index * (p ^ k * c) := mul_comm _ _
        _ = p ^ k * m := hm_n
        _ = p ^ k * (c * (m / c)) := by rw [← hm_c]
        _ = (p ^ k * c) * (m / c) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos hp.pos) hc_pos) h1
  have hc_lt_m : c < m := by
    have hle_m : c ≤ m := Nat.le_of_dvd hm0 hc_dvd_m
    refine lt_of_le_of_ne hle_m fun hcm => hN_ne_top ?_
    rw [hcm] at hN_card_c
    exact subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, hcard]; exact hN_card_c)
  have hdvd_mc_fact : 2 * (p ^ k * m) ∣ (m / c).factorial := by
    have hf := two_mul_card_dvd_index_factorial hnc N hN_ne_top
    rwa [hcard, hN_idx_eq] at hf
  -- `n_p(N) > 1` because `P₀` and `Q` are two distinct Sylow `p`-subgroups inside `N`!
  let _ : Finite (Sylow p N) := finite_sylow N p
  have hn_p_N_ge2 : 2 ≤ Nat.card (Sylow p N) := by
    by_contra hlt2
    have hsubN : Subsingleton (Sylow p N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨R₁, h1⟩ := (isPGroup_subgroupOf_of_le P₀.isPGroup' le_rfl hP0_le_N).exists_le_sylow
    obtain ⟨R₂, h2⟩ := (isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl hQ_le_N).exists_le_sylow
    have hR12 : R₁ = R₂ := Subsingleton.elim R₁ R₂
    have hnot_p_c : ¬ p ∣ c := fun hpc => hpm (dvd_trans hpc hc_dvd_m)
    have hc_pos : 0 < c := by
      have hpN : 0 < Nat.card N := Nat.card_pos; rw [hN_card_c] at hpN; exact Nat.pos_of_mul_pos_left hpN
    have hR1_card := sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R₁
    have hP0N_card : Nat.card (P₀.toSubgroup.subgroupOf N) = p ^ k :=
      (card_subgroupOf_eq hP0_le_N).trans (hP_card P₀)
    have hQN_card : Nat.card (Q.toSubgroup.subgroupOf N) = p ^ k :=
      (card_subgroupOf_eq hQ_le_N).trans (hP_card Q)
    have he1 := subgroup_eq_of_le_of_card_eq h1 (hP0N_card.trans hR1_card.symm)
    have he2 := subgroup_eq_of_le_of_card_eq (hR12 ▸ h2) (hQN_card.trans hR1_card.symm)
    have hPQ : P₀.toSubgroup = Q.toSubgroup := by
      apply le_antisymm
      · intro x hx; have hxN : (⟨x, hP0_le_N hx⟩ : N) ∈ P₀.toSubgroup.subgroupOf N := hx
        rw [he1, ← he2] at hxN; exact hxN
      · intro x hx; have hxN : (⟨x, hQ_le_N hx⟩ : N) ∈ Q.toSubgroup.subgroupOf N := hx
        rw [he2, ← he1] at hxN; exact hxN
    exact hQ_ne (Sylow.ext hPQ).symm
  let R_N : Sylow p N := Classical.arbitrary _
  have hc_pos : 0 < c := by
    have hpN : 0 < Nat.card N := Nat.card_pos; rw [hN_card_c] at hpN; exact Nat.pos_of_mul_pos_left hpN
  have hnot_p_c : ¬ p ∣ c := fun hpc => hpm (dvd_trans hpc hc_dvd_m)
  have hRN_card := sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R_N
  have hRN_idx : R_N.toSubgroup.index = c := by
    have hm_r := R_N.toSubgroup.index_mul_card
    change R_N.toSubgroup.index * Nat.card R_N = Nat.card N at hm_r
    rw [hRN_card, hN_card_c, mul_comm (p ^ k) c] at hm_r
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hm_r
  let r := Nat.card (Sylow p N)
  have hr_dvd_c : r ∣ c := hRN_idx ▸ Sylow.card_dvd_index R_N
  have hr_mod : r % p = 1 :=
    Eq.trans (card_sylow_modEq_one p N) (Nat.mod_eq_of_lt hp.one_lt)
  have hc_gt1 : 1 < c := by
    have hr_le_c : r ≤ c := Nat.le_of_dvd hc_pos hr_dvd_c
    omega
  -- Prove `r < d` strictly by embedding `Sylow p N ↪ Sylow p S`!
  let _ : Fintype (Sylow p N) := Fintype.ofFinite (Sylow p N)
  have hfact_S_p : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_pos hp.pos k).ne' hm0.ne',
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  let embedSylow : Sylow p N → Sylow p S := fun R =>
    Sylow.ofCard (R.toSubgroup.map N.subtype) (by
      rw [Subgroup.card_map_of_injective Subtype.val_injective,
        sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R, hfact_S_p])
  have hembed_inj : Function.Injective embedSylow := by
    intro R₁ R₂ h12
    have hset : ((R₁.toSubgroup.map N.subtype : Subgroup S) : Set S) =
        ((R₂.toSubgroup.map N.subtype : Subgroup S) : Set S) := by
      have hc1 : (embedSylow R₁ : Subgroup S) = R₁.toSubgroup.map N.subtype := Sylow.coe_ofCard _ _
      have hc2 : (embedSylow R₂ : Subgroup S) = R₂.toSubgroup.map N.subtype := Sylow.coe_ofCard _ _
      rw [← hc1, ← hc2, h12]
    apply Sylow.ext; ext x
    constructor
    · intro hx
      have hm : (x : S) ∈ (R₁.toSubgroup.map N.subtype : Set S) := ⟨x, hx, rfl⟩
      rw [hset] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (Subtype.val_injective hyx) ▸ hy
    · intro hx
      have hm : (x : S) ∈ (R₂.toSubgroup.map N.subtype : Set S) := ⟨x, hx, rfl⟩
      rw [← hset] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (Subtype.val_injective hyx) ▸ hy
  have hr_le_d : r ≤ d := by
    dsimp [r, d]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective embedSylow hembed_inj
  have hr_lt_d : r < d := by
    refine lt_of_le_of_ne hr_le_d fun hrd => hN_ne_top ?_
    have hbij : Function.Bijective embedSylow :=
      (Fintype.bijective_iff_injective_and_card embedSylow).mpr
        ⟨hembed_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hrd⟩
    let S_conj : Set S := {y : S | ∃ (g : S) (x : S), x ∈ P₀ ∧ g * x * g⁻¹ = y}
    let H_conj : Subgroup S := Subgroup.closure S_conj
    have hH_norm : H_conj.Normal := by
      refine ⟨fun n hn g => ?_⟩
      refine Subgroup.closure_induction (p := fun n _ => g * n * g⁻¹ ∈ H_conj)
        (fun y hy => by
          obtain ⟨u, x, hx, rfl⟩ := hy
          exact Subgroup.subset_closure ⟨g * u, x, hx, by group⟩)
        (by simp)
        (fun a b _ _ ha hb => by
          have hm : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [hm]; exact H_conj.mul_mem ha hb)
        (fun a _ ha => by
          have hi : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [hi]; exact H_conj.inv_mem ha) hn
    have hP0_le_H : P₀.toSubgroup ≤ H_conj := fun x hx =>
      Subgroup.subset_closure ⟨1, x, hx, by group⟩
    have hH_ne_bot : H_conj ≠ ⊥ := by
      intro hb
      have hc1 : Nat.card P₀.toSubgroup ≤ 1 := by
        have hd_card := Subgroup.card_dvd_of_le hP0_le_H
        rw [hb, Subgroup.card_bot] at hd_card
        exact Nat.le_of_dvd (by decide) hd_card
      rw [show Nat.card P₀.toSubgroup = p ^ k from hP_card P₀] at hc1
      have hgt1 : 1 < p ^ k := calc
        1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hH_top : H_conj = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H_conj hH_norm).resolve_left hH_ne_bot
    have hH_le_N : H_conj ≤ N := by
      rw [Subgroup.closure_le]
      rintro y ⟨g, x, hx, rfl⟩
      obtain ⟨R_g, hRg⟩ := hbij.2 (g • P₀)
      have hmem_smul : g * x * g⁻¹ ∈ (g • P₀).toSubgroup := ⟨x, hx, MulAut.conj_apply g x⟩
      rw [← hRg] at hmem_smul
      have hc_eq : (embedSylow R_g).toSubgroup = R_g.toSubgroup.map N.subtype :=
        Sylow.coe_ofCard _ _
      have hmem_map : g * x * g⁻¹ ∈ R_g.toSubgroup.map N.subtype := hc_eq ▸ hmem_smul
      obtain ⟨z, _, hz⟩ := hmem_map
      rw [← hz]; exact z.2
    exact top_unique (hH_top ▸ hH_le_N)
  exact hno_proper_c c hc_dvd_m hc_gt1 hc_lt_m hdvd_mc_fact r hr_dvd_c hn_p_N_ge2 hr_lt_d hr_mod

/-- Powerhouse 4 (Mutual prime-Sylow centralizer exclusion):
If `|S| = p * (q * u)` (`p ≠ q` primes, `¬ p ∣ u`, `¬ q ∣ u`, `¬ q ∣ p - 1`), and:
- every valid `d_p = n_p` satisfies `¬ (q ∣ d_p)`, AND
- every valid `d_q = n_q` satisfies `p ∣ d_q`,
then `S` cannot be simple! -/
lemma not_card_mutual_prime_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p q u : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hu0 : 0 < u) (hpu : ¬ p ∣ u) (hqu : ¬ q ∣ u)
    (hq_not_p1 : ¬ q ∣ p - 1)
    (hdp_no_q : ∀ dp : ℕ, dp ∣ q * u → 1 < dp → dp % p = 1 →
      2 * (p * (q * u)) ∣ dp.factorial →
      Nat.gcd (p - 1) ((q * u) / dp) ≠ 1 → ¬ (q ∣ dp))
    (hdq_dvd_p : ∀ dq : ℕ, dq ∣ p * u → 1 < dq → dq % q = 1 →
      2 * (p * (q * u)) ∣ dq.factorial →
      Nat.gcd (q - 1) ((p * u) / dq) ≠ 1 → p ∣ dq)
    (hcard : Nat.card S = p * (q * u)) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Finite (Sylow q S) := finite_sylow S q
  let mp := q * u
  have hmp0 : 0 < mp := Nat.mul_pos hq.pos hu0
  have hnot_p_mp : ¬ p ∣ mp := fun h => by
    rcases hp.dvd_mul.mp h with hpq_d | hpu_d
    · exact hpq ((hq.eq_one_or_self_of_dvd p hpq_d).resolve_left hp.ne_one)
    · exact hpu hpu_d
  have hcard_p : Nat.card S = p ^ 1 * mp := by rw [pow_one]; exact hcard
  have hp_dvd_S : p ∣ Nat.card S := ⟨mp, hcard⟩
  have hdp_ge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd_S
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p := by simpa using sylow_card_of_eq_pow_mul p 1 mp hp hmp0 hnot_p_mp hcard_p P
  have hP_idx : P.toSubgroup.index = mp := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard, mul_comm p mp] at hm
    exact Nat.eq_of_mul_eq_mul_right hp.pos hm
  let dp := Nat.card (Sylow p S)
  have hdp_dvd : dp ∣ mp := hP_idx ▸ Sylow.card_dvd_index P
  have hdp_mod : dp % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  let Np := Subgroup.normalizer (P : Set S)
  have hNp_idx : Np.index = dp := (Sylow.card_eq_index_normalizer P).symm
  have hNp_ne_top : Np ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hNp_idx; omega
  have hdp_fact := two_mul_card_dvd_index_factorial hnc Np hNp_ne_top
  rw [hcard, hNp_idx] at hdp_fact
  have hdp_cop : Nat.gcd (p - 1) (mp / dp) ≠ 1 := by
    simpa using sylow_not_coprime_aut hnc p 1 mp hp (Or.inl rfl) hmp0 hnot_p_mp hcard_p
  have hnot_q_dp : ¬ q ∣ dp := hdp_no_q dp hdp_dvd (by omega) hdp_mod hdp_fact hdp_cop
  -- Hence `dp ∣ u`, so `q ∣ mp / dp`!
  have hdp_dvd_u : dp ∣ u :=
    (hq.coprime_iff_not_dvd.mpr hnot_q_dp).symm.dvd_of_dvd_mul_left hdp_dvd
  have hq_dvd_mpd : q ∣ mp / dp := by
    obtain ⟨w, hw⟩ := hdp_dvd_u
    refine ⟨w, ?_⟩
    have hmul : dp * (mp / dp) = dp * (q * w) :=
      (Nat.mul_div_cancel' hdp_dvd).trans (by dsimp [mp]; rw [hw]; ring)
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  -- By `sylow_index_centralizer_primes_dvd`, `q` divides `|C_{Np}(P)|`!
  obtain ⟨r_idx, _, _, hNp_card, hNp_mul_CN, hr_primes⟩ :=
    sylow_index_centralizer_primes_dvd hnc p 1 mp hp (Or.inl rfl) hmp0 hnot_p_mp hcard_p P
  rw [pow_one] at hNp_card hr_primes
  let C_N := (Subgroup.centralizer (P : Set S)).subgroupOf Np
  have hq_dvd_Np : q ∣ Nat.card Np := by
    rw [hNp_card]; exact dvd_mul_of_dvd_right hq_dvd_mpd p
  rw [hNp_mul_CN] at hq_dvd_Np
  have hq_not_r : ¬ q ∣ r_idx := fun hqr => hq_not_p1 (hr_primes q hq hqr)
  have hq_dvd_CN : q ∣ Nat.card C_N := (hq.dvd_mul.mp hq_dvd_Np).resolve_left hq_not_r
  let _ : Fintype C_N := Fintype.ofFinite C_N
  have hq_dvd_CN_fin : q ∣ Fintype.card C_N := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨y_sub, hy_ord⟩ := exists_prime_orderOf_dvd_card q hq_dvd_CN_fin
  let y : S := y_sub.1.1
  have hy_cent : y ∈ Subgroup.centralizer (P : Set S) := y_sub.2
  have hy_ord_S : orderOf y = q := by
    have hinj : Function.Injective (fun z : C_N => (z.1.1 : S)) := fun a b h =>
      Subtype.ext (Subtype.ext h)
    exact (orderOf_injective (Np.subtype.comp C_N.subtype) hinj y_sub).trans hy_ord
  -- `Q = Sylow.ofCard (Subgroup.zpowers y)` is a Sylow `q`-subgroup of `S` centralized by `P`!
  let mq := p * u
  have hmq0 : 0 < mq := Nat.mul_pos hp.pos hu0
  have hnot_q_mq : ¬ q ∣ mq := fun h => by
    rcases hq.dvd_mul.mp h with hqp_d | hqu_d
    · exact hpq ((hp.eq_one_or_self_of_dvd q hqp_d).resolve_left hq.ne_one).symm
    · exact hqu hqu_d
  have hcard_q : Nat.card S = q ^ 1 * mq := by rw [pow_one, hcard]; ring
  have hfact_S_q : (Nat.card S).factorization q = 1 := by
    rw [hcard_q, Nat.factorization_mul (pow_pos hq.pos 1).ne' hmq0.ne',
      Finsupp.coe_add, Pi.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot_q_mq, add_zero]
  let Q : Sylow q S := Sylow.ofCard (Subgroup.zpowers y) (by
    rw [Nat.card_zpowers, hy_ord_S, hfact_S_q, pow_one])
  have hP_le_NQ : P.toSubgroup ≤ Subgroup.normalizer (Q : Set S) := by
    have hQ_coe : (Q : Set S) = (Subgroup.zpowers y : Set S) := by
      change ((Q : Subgroup S) : Set S) = _; rw [Sylow.coe_ofCard]
    rw [hQ_coe]
    refine le_trans (b := Subgroup.centralizer (Subgroup.zpowers y : Set S)) ?_
      (Subgroup.centralizer_le_normalizer (Subgroup.zpowers y : Set S))
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    clear hz
    have hxy : x * y = y * x := Subgroup.mem_centralizer_iff.mp hy_cent x hx
    induction n with
    | zero => simp
    | succ n' ih =>
      change y ^ ((n' : ℤ) + 1) * x = x * y ^ ((n' : ℤ) + 1)
      rw [zpow_add, zpow_one, mul_assoc, ← hxy, ← mul_assoc, ih, mul_assoc]
    | pred n' ih =>
      have hxy_inv : y⁻¹ * x = x * y⁻¹ := by
        calc y⁻¹ * x = y⁻¹ * (x * y) * y⁻¹ := by group
          _ = y⁻¹ * (y * x) * y⁻¹ := by rw [hxy]
          _ = x * y⁻¹ := by group
      change y ^ (-(n' : ℤ) - 1) * x = x * y ^ (-(n' : ℤ) - 1)
      rw [zpow_sub, zpow_one, mul_assoc, hxy_inv, ← mul_assoc, ih, mul_assoc]
  -- Now inspect `dq = Nat.card (Sylow q S)`:
  have hq_dvd_S : q ∣ Nat.card S := by rw [hcard_q, pow_one]; exact dvd_mul_right q mq
  have hdq_ge2 : 2 ≤ Nat.card (Sylow q S) := two_le_card_sylow hnc hq hq_dvd_S
  have hQ_card : Nat.card Q = q := by simpa using sylow_card_of_eq_pow_mul q 1 mq hq hmq0 hnot_q_mq hcard_q Q
  have hQ_idx : Q.toSubgroup.index = mq := by
    have hm := Q.toSubgroup.index_mul_card
    change Q.toSubgroup.index * Nat.card Q = Nat.card S at hm
    rw [hQ_card, hcard_q, pow_one, mul_comm q mq] at hm
    exact Nat.eq_of_mul_eq_mul_right hq.pos hm
  let dq := Nat.card (Sylow q S)
  have hdq_dvd : dq ∣ mq := hQ_idx ▸ Sylow.card_dvd_index Q
  have hdq_mod : dq % q = 1 :=
    Eq.trans (card_sylow_modEq_one q S) (Nat.mod_eq_of_lt hq.one_lt)
  let Nq := Subgroup.normalizer (Q : Set S)
  have hNq_idx : Nq.index = dq := (Sylow.card_eq_index_normalizer Q).symm
  have hNq_ne_top : Nq ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hNq_idx; omega
  have hdq_fact := two_mul_card_dvd_index_factorial hnc Nq hNq_ne_top
  rw [hcard, hNq_idx] at hdq_fact
  have hdq_cop : Nat.gcd (q - 1) (mq / dq) ≠ 1 := by
    simpa using sylow_not_coprime_aut hnc q 1 mq hq (Or.inl rfl) hmq0 hnot_q_mq hcard_q
  have hp_dvd_dq : p ∣ dq := hdq_dvd_p dq hdq_dvd (by omega) hdq_mod hdq_fact hdq_cop
  -- Meanwhile `P ≤ Nq` gives `p ∣ Nat.card Nq`, so `p * p ∣ dq * Nat.card Nq = Nat.card S = p * (q * u)`!
  have hp_dvd_Nq : p ∣ Nat.card Nq := by
    have hd := Subgroup.card_dvd_of_le hP_le_NQ
    rwa [show Nat.card P.toSubgroup = p from hP_card] at hd
  have hpp_dvd : p * p ∣ Nat.card S := by
    rw [← Nq.index_mul_card, hNq_idx]
    exact mul_dvd_mul hp_dvd_dq hp_dvd_Nq
  rw [hcard] at hpp_dvd
  have hp_dvd_qu : p ∣ q * u := (mul_dvd_mul_iff_left hp.ne_zero).mp hpp_dvd
  exact hnot_p_mp hp_dvd_qu

/-!
Fast `O(√m)` + `q_max` decidable wrappers so `decide` runs in `< 1ms` per candidate!
-/

lemma forall_dvd_of_sqrt {m s : ℕ} (hm0 : 0 < m) (hms : m < (s + 1) ^ 2)
    (P : ℕ → Prop)
    (h : ∀ i : Fin (s + 1), 0 < i.val → i.val ∣ m → P i.val ∧ P (m / i.val)) :
    ∀ d : ℕ, d ∣ m → P d := by
  intro d hdvd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
  by_cases hle : d ≤ s
  · exact (h ⟨d, Nat.lt_succ_of_le hle⟩ hd0 hdvd).1
  · let e := m / d
    have hmul : d * e = m := Nat.mul_div_cancel' hdvd
    have he_dvd : e ∣ m := ⟨d, by rw [mul_comm, hmul]⟩
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hm0
    have he_le : e ≤ s := by
      by_contra hgt
      have hd_ge : s + 1 ≤ d := by omega
      have he_ge : s + 1 ≤ e := by omega
      have hsq : (s + 1) ^ 2 ≤ d * e := by
        rw [sq]; exact Nat.mul_le_mul hd_ge he_ge
      omega
    have hd_eq : m / e = d := by
      have h1 : e * (m / e) = e * d :=
        (Nat.mul_div_cancel' he_dvd).trans (by rw [← hmul, mul_comm])
      exact Nat.eq_of_mul_eq_mul_left he0 h1
    rw [← hd_eq]
    exact (h ⟨e, Nat.lt_succ_of_le he_le⟩ he0 he_dvd).2

lemma dvd_fact_implies_fast {n q_max d : ℕ} (hq : q_max.Prime) (hqn : q_max ∣ n)
    (hfact : 2 * n ∣ d.factorial) :
    q_max ≤ d ∧ (d ≤ 25 → 2 * n ∣ d.factorial) :=
  ⟨hq.dvd_factorial.mp (dvd_trans hqn (dvd_trans (dvd_mul_left n 2) hfact)), fun _ => hfact⟩

def b_is_valid_sylow (n p q_max d : ℕ) : Bool :=
  Nat.ble 2 d && (d % p == 1) && Nat.ble q_max d &&
    (!(Nat.ble d 25) || (d.factorial % (2 * n) == 0))

lemma b_is_valid_sylow_true {n p q_max d : ℕ}
    (hd1 : 1 < d) (hmod : d % p = 1) (hq : q_max ≤ d)
    (h25 : d ≤ 25 → 2 * n ∣ d.factorial) :
    b_is_valid_sylow n p q_max d = true := by
  unfold b_is_valid_sylow
  have h1 : Nat.ble 2 d = true := Nat.ble_eq.mpr hd1
  have h2 : (d % p == 1) = true := beq_iff_eq.mpr hmod
  have h3 : Nat.ble q_max d = true := Nat.ble_eq.mpr hq
  have h4 : (!(Nat.ble d 25) || (d.factorial % (2 * n) == 0)) = true := by
    cases hble : Nat.ble d 25
    · rfl
    · have hd25 : d ≤ 25 := Nat.ble_eq.mp hble
      have hdv : d.factorial % (2 * n) = 0 := Nat.mod_eq_zero_of_dvd (h25 hd25)
      simp [hdv]
  simp [h1, h2, h3, h4]

def b_forall_dvd (m s : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (s + 1)).all (fun i => !(Nat.ble 1 i && (m % i == 0)) || (f i && f (m / i)))

lemma b_forall_dvd_sound {m s : ℕ} (hm0 : 0 < m) (hms : m < (s + 1) ^ 2)
    (f : ℕ → Bool) (h : b_forall_dvd m s f = true) :
    ∀ d : ℕ, d ∣ m → f d = true := by
  have hall : ∀ i : Fin (s + 1), 0 < i.val → i.val ∣ m → f i.val = true ∧ f (m / i.val) = true := by
    intro i hi0 hid
    have hmem : (!(Nat.ble 1 i.val && (m % i.val == 0)) || (f i.val && f (m / i.val))) = true :=
      List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
    have hb1 : Nat.ble 1 i.val = true := Nat.ble_eq.mpr hi0
    have hb2 : (m % i.val == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hid)
    rw [hb1, hb2] at hmem
    simpa using hmem
  exact forall_dvd_of_sqrt hm0 hms (fun x => f x = true) hall

def b_kill_no_sylow (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d => !(b_is_valid_sylow n p q_max d))

lemma kill_no_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk : 1 ≤ k) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_no_sylow p k m s q_max = true)
    (hcard : Nat.card S = p ^ k * m) : False := by
  refine not_card_eq_pow_mul_no_valid_sylow hnc p k m hp hk hm0 hpm ?_ hcard
  intro d hd1 hd_dvd hd_mod hd_fact
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hnot := b_forall_dvd_sound hm0 hms _ hdec d.val hd_dvd
  rw [hval] at hnot
  cases hnot

def b_kill_coprime_aut (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d => !(b_is_valid_sylow n p q_max d) || (Nat.gcd (p ^ k - 1) (m / d) == 1))

lemma kill_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_coprime_aut p k m s q_max = true)
    (hcard : Nat.card S = p ^ k * m) : False := by
  refine not_card_eq_prime_or_sq_mul_coprime_aut hnc p k m hp hk12 hm0 hpm ?_ hcard
  intro d hd1 hd_dvd hd_mod hd_fact
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hor := b_forall_dvd_sound hm0 hms _ hdec d.val hd_dvd
  rw [hval] at hor
  exact beq_iff_eq.mp (by simpa using hor)

def b_kill_frobenius_sq (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d =>
    !(b_is_valid_sylow n p q_max d) ||
    ((k == 2) && (Nat.gcd (p ^ 2 - 1) (m / d) == 1)) ||
    (!(((d - 1) % (p ^ 2)) == 0) &&
      b_forall_dvd m s (fun c =>
        !(Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
          (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * n) == 0))) ||
        b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)))))

lemma kill_frobenius_sq {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk2 : 2 ≤ k) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_frobenius_sq p k m s q_max = true)
    (hcard : Nat.card S = p ^ k * m) : False := by
  refine not_card_eq_pow_mul_frobenius_strict hnc p k m hp hk2 hm0 hpm ?_ hcard
  intro d hd_dvd hd1 hd_mod hd_fact hk2_cop
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hd_row := b_forall_dvd_sound hm0 hms _ hdec d hd_dvd
  have hk2_false : ((k == 2) && (Nat.gcd (p ^ 2 - 1) (m / d) == 1)) = false := by
    cases hk_eq : (k == 2)
    · rfl
    · have hk2' : k = 2 := beq_iff_eq.mp hk_eq
      have hne := hk2_cop hk2'
      cases hg_eq : (Nat.gcd (p ^ 2 - 1) (m / d) == 1)
      · rfl
      · exact absurd (beq_iff_eq.mp hg_eq) hne
  rw [hval, hk2_false] at hd_row
  have hd_and : (!(((d - 1) % (p ^ 2)) == 0) &&
      b_forall_dvd m s (fun c =>
        !(Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
          (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0))) ||
        b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)))) = true := by
    simpa using hd_row
  obtain ⟨hmod_b, hc_b⟩ := Bool.and_eq_true_iff.mp hd_and
  refine ⟨?_, fun c hc_dvd hc1 hcm hc_fact r hr_dvd hr1 hrd => ?_⟩
  · intro h0
    simp [h0] at hmod_b
  obtain ⟨hqc_le, hc25⟩ := dvd_fact_implies_fast hq hq_dvd hc_fact
  have hc_row := b_forall_dvd_sound hm0 hms _ hc_b c hc_dvd
  have hc_cond : (Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
      (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0))) = true := by
    have b1 : Nat.ble 2 c = true := Nat.ble_eq.mpr hc1
    have b2 : Nat.ble (c + 1) m = true := Nat.ble_eq.mpr hcm
    have b3 : Nat.ble q_max (m / c) = true := Nat.ble_eq.mpr hqc_le
    have b4 : (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0)) = true := by
      cases hb25 : Nat.ble (m / c) 25
      · rfl
      · have hdv := Nat.mod_eq_zero_of_dvd (hc25 (Nat.ble_eq.mp hb25))
        simp [hdv]
    simp [b1, b2, b3, b4]
  rw [hc_cond] at hc_row
  have hc_all : b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)) = true := by
    simpa using hc_row
  have hc_pos : 0 < c := by omega
  have hcs : c < (s + 1) ^ 2 := lt_trans hcm hms
  have hr_row := b_forall_dvd_sound hc_pos hcs _ hc_all r hr_dvd
  have hr_cond : (Nat.ble 2 r && Nat.ble (r + 1) d) = true := by
    simp [Nat.ble_eq.mpr hr1, Nat.ble_eq.mpr hrd]
  rw [hr_cond] at hr_row
  intro hrmod
  rw [hrmod] at hr_row
  cases hr_row

def b_kill_mutual_cent (p q u sp sq q_max : ℕ) : Bool :=
  let n := p * (q * u)
  let mp := q * u
  let mq := p * u
  b_forall_dvd mp sp (fun dp =>
    !(b_is_valid_sylow n p q_max dp) || (Nat.gcd (p - 1) (mp / dp) == 1) || !((dp % q) == 0)) &&
  b_forall_dvd mq sq (fun dq =>
    !(b_is_valid_sylow n q q_max dq) || (Nat.gcd (q - 1) (mq / dq) == 1) || ((dq % p) == 0))

lemma kill_mutual_cent {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p q u sp sq q_max : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hu0 : 0 < u) (hpu : ¬ p ∣ u) (hqu : ¬ q ∣ u) (hq_not_p1 : ¬ q ∣ p - 1)
    (hsp : q * u < (sp + 1) ^ 2) (hsq : p * u < (sq + 1) ^ 2)
    (hqmax : q_max.Prime) (hqmax_dvd : q_max ∣ p * (q * u))
    (hdec : b_kill_mutual_cent p q u sp sq q_max = true)
    (hcard : Nat.card S = p * (q * u)) : False := by
  obtain ⟨hdec_p, hdec_q⟩ := Bool.and_eq_true_iff.mp hdec
  refine not_card_mutual_prime_centralizer hnc p q u hp hq hpq hu0 hpu hqu hq_not_p1 ?_ ?_ hcard
  · intro dp hdp_dvd hdp1 hdp_mod hdp_fact hdp_cop
    obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hqmax hqmax_dvd hdp_fact
    have hval := b_is_valid_sylow_true hdp1 hdp_mod hq_le h25
    have hrow := b_forall_dvd_sound (Nat.mul_pos hq.pos hu0) hsp _ hdec_p dp hdp_dvd
    have hcop_f : (Nat.gcd (p - 1) ((q * u) / dp) == 1) = false := by
      cases hg : (Nat.gcd (p - 1) ((q * u) / dp) == 1)
      · rfl
      · exact absurd (beq_iff_eq.mp hg) hdp_cop
    rw [hval, hcop_f] at hrow
    intro hq_dv
    rw [Nat.mod_eq_zero_of_dvd hq_dv] at hrow
    cases hrow
  · intro dq hdq_dvd hdq1 hdq_mod hdq_fact hdq_cop
    obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hqmax hqmax_dvd hdq_fact
    have hval := b_is_valid_sylow_true hdq1 hdq_mod hq_le h25
    have hrow := b_forall_dvd_sound (Nat.mul_pos hp.pos hu0) hsq _ hdec_q dq hdq_dvd
    have hcop_f : (Nat.gcd (q - 1) ((p * u) / dq) == 1) = false := by
      cases hg : (Nat.gcd (q - 1) ((p * u) / dq) == 1)
      · rfl
      · exact absurd (beq_iff_eq.mp hg) hdq_cop
    rw [hval, hcop_f] at hrow
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (by simpa using hrow))


lemma prime_dvd_pow_mul_pow {r p a q b : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hdvd : r ∣ p ^ a * q ^ b) : r = p ∨ r = q := by
  rcases hr.dvd_mul.mp hdvd with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h2))

lemma not_three_primes_of_two_primes {n : ℕ} (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ n ∧ p2 ∣ n ∧ p3 ∣ n)
    (hcard : n = p ^ a * q ^ b) : False := by
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, hlt12, hlt23, hd1, hd2, hd3⟩ := hex3
  rw [hcard] at hd1 hd2 hd3
  have e1 := prime_dvd_pow_mul_pow hp1 hp hq hd1
  have e2 := prime_dvd_pow_mul_pow hp2 hp hq hd2
  have e3 := prime_dvd_pow_mul_pow hp3 hp hq hd3
  omega

lemma minFac_eq_three_or_five_of_lt_49049 {n : ℕ} (hgt1 : 1 < n) (hodd : Odd n)
    (hcube : (n.minFac) ^ 3 ∣ n) (hlt : n < 49049)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ n ∧ p2 ∣ n ∧ p3 ∣ n) :
    n.minFac = 3 ∨ n.minFac = 5 := by
  set p := n.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hp_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_lt7 : p < 7 := by
    by_contra hge7
    have hp7 : 7 ≤ p := by omega
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h23, hd1, hd2, hd3⟩ := hex3
    have hp_le_p1 : p ≤ p1 := hp_def ▸ Nat.minFac_le_of_dvd hp1.two_le hd1
    have hp_lt_p2 : p < p2 := lt_of_le_of_lt hp_le_p1 h12
    have hp_lt_p3 : p < p3 := lt_trans hp_lt_p2 h23
    have hp2_ge11 : 11 ≤ p2 := by
      have hnp8 : p2 ≠ 8 := fun h => by rw [h] at hp2; revert hp2; decide
      have hnp9 : p2 ≠ 9 := fun h => by rw [h] at hp2; revert hp2; decide
      have hnp10 : p2 ≠ 10 := fun h => by rw [h] at hp2; revert hp2; decide
      omega
    have hp3_ge13 : 13 ≤ p3 := by
      have hnp12 : p3 ≠ 12 := fun h => by rw [h] at hp3; revert hp3; decide
      omega
    have hcop_p_p2 : Nat.Coprime p p2 :=
      (hp.coprime_iff_not_dvd).mpr fun hd => by
        have heq := (Nat.prime_dvd_prime_iff_eq hp hp2).mp hd; omega
    have hcop_p3_p2 : Nat.Coprime (p ^ 3) p2 := hcop_p_p2.pow_left 3
    have hdvd12 : p ^ 3 * p2 ∣ n := hcop_p3_p2.mul_dvd_of_dvd_of_dvd hcube hd2
    have hcop_p_p3 : Nat.Coprime p p3 :=
      (hp.coprime_iff_not_dvd).mpr fun hd => by
        have heq := (Nat.prime_dvd_prime_iff_eq hp hp3).mp hd; omega
    have hcop_p2_p3 : Nat.Coprime p2 p3 :=
      (hp2.coprime_iff_not_dvd).mpr fun hd => by
        have heq := (Nat.prime_dvd_prime_iff_eq hp2 hp3).mp hd; omega
    have hcop_12_3 : Nat.Coprime (p ^ 3 * p2) p3 :=
      (hcop_p_p3.pow_left 3).mul_left hcop_p2_p3
    have hdvd123 : p ^ 3 * p2 * p3 ∣ n := hcop_12_3.mul_dvd_of_dvd_of_dvd hdvd12 hd3
    have hle_n : p ^ 3 * p2 * p3 ≤ n := Nat.le_of_dvd (by omega) hdvd123
    have h49049 : 49049 ≤ p ^ 3 * p2 * p3 := by
      have h7_3 : 343 ≤ p ^ 3 := Nat.pow_le_pow_left hp7 3
      have hmul1 : 343 * 11 ≤ p ^ 3 * p2 := Nat.mul_le_mul h7_3 hp2_ge11
      have hmul2 : (343 * 11) * 13 ≤ (p ^ 3 * p2) * p3 := Nat.mul_le_mul hmul1 hp3_ge13
      omega
    omega
  have hnp4 : p ≠ 4 := fun h => by rw [h] at hp; revert hp; decide
  have hnp6 : p ≠ 6 := fun h => by rw [h] at hp; revert hp; decide
  omega


set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 19 ≤ j) (hj_hi : j ≤ 30)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 13 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 41 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 43 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 5 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 47 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 7 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 17 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 53 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 5 1 297 17 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 19 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 59 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 61 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_1 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 31 ≤ j) (hj_hi : j ≤ 42)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 5 7 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 5 1 351 18 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 67 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 23 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 71 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 73 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 5 2 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 3 77 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 79 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 7 3 0 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 83 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 17 1 135 11 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 43 ≤ j) (hj_hi : j ≤ 54)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 29 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 89 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 7 1 351 18 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 31 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 19 1 135 11 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 97 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 11 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 101 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 103 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 4 35 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 107 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 109 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_3 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 55 ≤ j) (hj_hi : j ≤ 66)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 37 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 113 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 23 1 135 11 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 5 13 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 3 119 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 11 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 41 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 5 3 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 127 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 43 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 131 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 19 1 189 13 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_4 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 67 ≤ j) (hj_hi : j ≤ 78)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 6 5 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 137 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 139 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 47 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 11 1 351 18 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 29 1 135 11 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 7 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 149 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 151 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 17 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 31 1 135 11 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 157 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_5 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 79 ≤ j) (hj_hi : j ≤ 90)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 53 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 3 161 12 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 163 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 5 1 891 29 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 167 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 13 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 19 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 173 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_frobenius_sq hnc 5 2 189 13 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 59 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 179 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 181 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_6 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 91 ≤ j) (hj_hi : j ≤ 102)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 61 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 37 1 135 11 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 17 1 297 17 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 6 7 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 191 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 193 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 5 1 1053 32 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 197 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 199 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 67 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 29 1 189 13 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 41 1 135 11 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_7 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 103 ≤ j) (hj_hi : j ≤ 114)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 5 23 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 19 1 297 17 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 211 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 71 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 43 1 135 11 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 7 1 837 28 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 73 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 3 221 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 223 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 5 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 227 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 229 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_8 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 115 ≤ j) (hj_hi : j ≤ 126)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact kill_no_sylow hnc 3 4 77 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 233 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 47 1 135 11 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 79 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 239 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 241 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 8 3 0 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 5 1 1323 36 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 13 1 513 22 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 83 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 251 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 23 1 297 17 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_9 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 127 ≤ j) (hj_hi : j ≤ 138)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact kill_no_sylow hnc 17 1 405 20 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 257 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 37 1 189 13 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 5 29 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 263 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 53 1 135 11 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 89 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 269 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 271 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_mutual_cent hnc 13 7 81 23 32 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_frobenius_sq hnc 5 2 297 17 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 277 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_10 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 139 ≤ j) (hj_hi : j ≤ 150)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 5 31 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 281 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 283 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 19 1 405 20 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 41 1 189 13 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 17 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 97 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 293 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 59 1 135 11 59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 6 11 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 3 299 17 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 43 1 189 13 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_11 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 151 ≤ j) (hj_hi : j ≤ 162)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 101 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 61 1 135 11 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 307 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 103 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 311 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 313 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 5 35 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 317 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 29 1 297 17 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 4 107 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 17 1 513 22 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 5 2 351 18 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_12 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 163 ≤ j) (hj_hi : j ≤ 174)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 4 109 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 3 3 329 18 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 331 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 37 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_coprime_aut hnc 5 1 1809 42 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 337 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 113 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 31 1 297 17 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 7 3 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 23 1 405 20 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 347 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 349 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p3_chunk_13 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 175 ≤ j) (hj_hi : j ≤ 184)
    (hcard : Nat.card S = 27 * (2 * j + 1)) : False := by
  interval_cases j
  · exact not_three_primes_of_two_primes 3 6 13 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 353 1 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 71 1 135 11 71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 3 4 119 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 359 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 3 19 2 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 4 11 2 (by decide) (by decide) hex3 (by omega)
  · exact kill_no_sylow hnc 73 1 135 11 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 3 3 367 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 3 5 41 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p5_chunk_0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hn3 : ¬ 3 ∣ Nat.card S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 4 ≤ j) (hj_hi : j ≤ 15)
    (hcard : Nat.card S = 125 * (2 * j + 1)) : False := by
  interval_cases j
  · exact hn3 ⟨375, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 11 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 13 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨625, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 17 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 19 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨875, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 23 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 5 5 0 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨1125, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 29 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 31 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p5_chunk_1 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hn3 : ¬ 3 ∣ Nat.card S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 16 ≤ j) (hj_hi : j ≤ 27)
    (hcard : Nat.card S = 125 * (2 * j + 1)) : False := by
  interval_cases j
  · exact hn3 ⟨1375, by omega⟩
  · exact not_three_primes_of_two_primes 5 4 7 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 37 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨1625, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 41 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 43 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨1875, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 47 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 7 2 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨2125, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 53 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 4 11 1 (by decide) (by decide) hex3 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_p5_chunk_2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hn3 : ¬ 3 ∣ Nat.card S)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S)
    (j : ℕ) (hj_lo : 28 ≤ j) (hj_hi : j ≤ 39)
    (hcard : Nat.card S = 125 * (2 * j + 1)) : False := by
  interval_cases j
  · exact hn3 ⟨2375, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 59 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 61 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨2625, by omega⟩
  · exact not_three_primes_of_two_primes 5 4 13 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 67 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨2875, by omega⟩
  · exact not_three_primes_of_two_primes 5 3 71 1 (by decide) (by decide) hex3 (by omega)
  · exact not_three_primes_of_two_primes 5 3 73 1 (by decide) (by decide) hex3 (by omega)
  · exact hn3 ⟨3125, by omega⟩
  · exact kill_no_sylow hnc 5 3 77 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_three_primes_of_two_primes 5 3 79 1 (by decide) (by decide) hex3 (by omega)

theorem not_odd_simple_range (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S))
    (hcube : ((Nat.card S).minFac) ^ 3 ∣ Nat.card S)
    (hge : 1000 ≤ Nat.card S) (hlt : Nat.card S < 10000)
    (hex3 : ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p1 ∣ Nat.card S ∧ p2 ∣ Nat.card S ∧ p3 ∣ Nat.card S) :
    False := by
  have hgt1 : 1 < Nat.card S := by omega
  have hp35 := minFac_eq_three_or_five_of_lt_49049 hgt1 hodd hcube (by omega) hex3
  obtain ⟨m, hm_eq⟩ := hcube
  have hm_odd : Odd m := by
    by_contra hmev
    have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hmev)
    have h2S : 2 ∣ Nat.card S := hm_eq ▸ dvd_mul_of_dvd_right h2m _
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2S)
  obtain ⟨j, rfl⟩ := hm_odd
  rcases hp35 with hp3 | hp5
  · rw [hp3] at hm_eq
    change Nat.card S = 27 * (2 * j + 1) at hm_eq
    by_cases h_sp_102 : j ≤ 102
    ·
      by_cases h_sp_54 : j ≤ 54
      ·
        by_cases h_sp_30 : j ≤ 30
        ·
          exact kill_p3_chunk_0 hnc hex3 j (by omega) (by omega) (by omega)
        ·
          by_cases h_sp_42 : j ≤ 42
          ·
            exact kill_p3_chunk_1 hnc hex3 j (by omega) (by omega) (by omega)
          ·
            exact kill_p3_chunk_2 hnc hex3 j (by omega) (by omega) (by omega)
      ·
        by_cases h_sp_78 : j ≤ 78
        ·
          by_cases h_sp_66 : j ≤ 66
          ·
            exact kill_p3_chunk_3 hnc hex3 j (by omega) (by omega) (by omega)
          ·
            exact kill_p3_chunk_4 hnc hex3 j (by omega) (by omega) (by omega)
        ·
          by_cases h_sp_90 : j ≤ 90
          ·
            exact kill_p3_chunk_5 hnc hex3 j (by omega) (by omega) (by omega)
          ·
            exact kill_p3_chunk_6 hnc hex3 j (by omega) (by omega) (by omega)
    ·
      by_cases h_sp_138 : j ≤ 138
      ·
        by_cases h_sp_114 : j ≤ 114
        ·
          exact kill_p3_chunk_7 hnc hex3 j (by omega) (by omega) (by omega)
        ·
          by_cases h_sp_126 : j ≤ 126
          ·
            exact kill_p3_chunk_8 hnc hex3 j (by omega) (by omega) (by omega)
          ·
            exact kill_p3_chunk_9 hnc hex3 j (by omega) (by omega) (by omega)
      ·
        by_cases h_sp_162 : j ≤ 162
        ·
          by_cases h_sp_150 : j ≤ 150
          ·
            exact kill_p3_chunk_10 hnc hex3 j (by omega) (by omega) (by omega)
          ·
            exact kill_p3_chunk_11 hnc hex3 j (by omega) (by omega) (by omega)
        ·
          by_cases h_sp_174 : j ≤ 174
          ·
            exact kill_p3_chunk_12 hnc hex3 j (by omega) (by omega) (by omega)
          ·
            exact kill_p3_chunk_13 hnc hex3 j (by omega) (by omega) (by omega)
  · have hn3 : ¬ 3 ∣ Nat.card S := fun hd3 => by
      have hle : (Nat.card S).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) hd3
      omega
    rw [hp5] at hm_eq
    change Nat.card S = 125 * (2 * j + 1) at hm_eq
    by_cases h_sp_15 : j ≤ 15
    ·
      exact kill_p5_chunk_0 hnc hn3 hex3 j (by omega) (by omega) (by omega)
    ·
      by_cases h_sp_27 : j ≤ 27
      ·
        exact kill_p5_chunk_1 hnc hn3 hex3 j (by omega) (by omega) (by omega)
      ·
        exact kill_p5_chunk_2 hnc hn3 hex3 j (by omega) (by omega) (by omega)

end OMA.OddSimple_1000_10000_H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  fun S _ _ _ hnc hodd hcube hge hlt hex3 =>
    OMA.OddSimple_1000_10000_H1.not_odd_simple_range S hnc hodd hcube hge hlt hex3
