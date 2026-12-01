import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Uniqueness of the finite nonabelian simple group of order 504 (PSL(2, 8))

Credit: @rubencampanacho
Reuses basic Sylow/transfer helpers from
`proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean`.
-/

namespace OMA.SimpleOrder504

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

-- Concrete model of PSL(2, 8) inside `Equiv.Perm (Fin 9)`
def y_p : Equiv.Perm (Fin 9) where
  toFun := ![0, 2, 3, 4, 5, 6, 7, 1, 8]
  invFun := ![0, 7, 1, 2, 3, 4, 5, 6, 8]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def u_p : Equiv.Perm (Fin 9) where
  toFun := ![1, 0, 4, 7, 2, 6, 5, 3, 8]
  invFun := ![1, 0, 4, 7, 2, 6, 5, 3, 8]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def t_p : Equiv.Perm (Fin 9) where
  toFun := ![8, 1, 7, 6, 5, 4, 3, 2, 0]
  invFun := ![8, 1, 7, 6, 5, 4, 3, 2, 0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def PSL2_8_Model : Subgroup (Equiv.Perm (Fin 9)) :=
  Subgroup.closure ({u_p, y_p, t_p} : Set (Equiv.Perm (Fin 9)))

-- Step 1: Every proper subgroup of a nonabelian simple group of order 504 has index ≥ 8 and card ≤ 63.
lemma proper_index_ge_eight {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 504) (H : Subgroup S) (hH : H ≠ ⊤) :
    8 ≤ H.index := by
  classical
  have hdvd := two_mul_card_dvd_index_factorial hnc H hH
  rw [hcard] at hdvd
  have hge7 : 7 ≤ H.index := by
    by_contra hlt
    set idx := H.index
    interval_cases idx <;> revert hdvd <;> decide
  by_contra hlt8
  have hidx7 : H.index = 7 := by omega
  obtain ⟨φ, hφ_inj⟩ := exists_inj_hom_alternating_of_index hnc H hH hidx7
  let K : Subgroup (alternatingGroup (Fin 7)) := φ.range
  have hK_card : Nat.card K = 504 := by
    have h1 := Nat.card_congr (Equiv.ofBijective (fun x : S => (⟨φ x, ⟨x, rfl⟩⟩ : K))
      ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩)
    rw [← h1, hcard]
  have hA7_card : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    have h : 2 * Nat.card (alternatingGroup (Fin 7)) = Nat.card (Equiv.Perm (Fin 7)) := by
      rw [← alternatingGroup.index_eq_two (α := Fin 7), Subgroup.index_mul_card]
    simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, show Nat.factorial 7 = 5040 by decide] at h ⊢
    omega
  have hK_idx : K.index = 5 := by
    have hm := K.index_mul_card
    rw [hK_card, hA7_card] at hm; omega
  have hK_ne_top : K ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hA7_simple : IsSimpleGroup (alternatingGroup (Fin 7)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hA7_nc : ¬ IsMulCommutative (alternatingGroup (Fin 7)) := by
    intro hcomm
    let a : alternatingGroup (Fin 7) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide⟩
    let b : alternatingGroup (Fin 7) := ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide⟩
    have hab : (a * b).1 0 = (b * a).1 0 := congrArg (fun x => x.1 0) (hcomm.is_comm.comm a b)
    revert hab; decide
  have hfact := two_mul_card_dvd_index_factorial hA7_nc K hK_ne_top
  rw [hA7_card, hK_idx] at hfact
  exact absurd hfact (by decide)

lemma proper_card_le_63 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 504) (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card H ≤ 63 := by
  have h8 := proper_index_ge_eight hnc hcard H hH
  have hm := H.index_mul_card
  rw [hcard] at hm
  have hle : 8 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ h8
  omega

-- Main isomorphism theorem: every finite nonabelian simple group of order 504 is isomorphic to PSL2_8_Model.
set_option maxHeartbeats 800000 in
theorem iso_psl2_8_model (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 504) :
    Nonempty (S ≃* PSL2_8_Model) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
  let _ : Fintype (Sylow 3 S) := Fintype.ofFinite _
  let _ : Fintype (Sylow 7 S) := Fintype.ofFinite _
  -- 1) Sylow 3-subgroups: `|P3| = 9`, commutative, `n_3 = 28`, `|N(P3)| = 18`.
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P =>
    sylow_card_of_eq_pow_mul 3 2 56 (by decide) (by decide) (by decide) hcard P
  have hP3_comm : ∀ P : Sylow 3 S, IsMulCommutative P.toSubgroup := fun P =>
    isMulCommutative_of_card_prime_sq (p := 3) (by decide) (hP3_card P)
  have hn3_eq28 : Nat.card (Sylow 3 S) = 28 := by
    have hge2 := two_le_card_sylow hnc (by decide : Nat.Prime 3) (by rw [hcard]; decide)
    let P₀ : Sylow 3 S := Classical.arbitrary _
    have hP₀_idx : P₀.toSubgroup.index = 56 := by
      have hm := P₀.toSubgroup.index_mul_card
      change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
      rw [hP3_card P₀, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 3 S) ∣ 56 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hmod : Nat.card (Sylow 3 S) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 S
    have hle : Nat.card (Sylow 3 S) ≤ 56 := Nat.le_of_dvd (by decide) hdvd
    have hN_ne : Subgroup.normalizer (P₀ : Set S) ≠ ⊤ := by
      intro htop
      have h1 : (Subgroup.normalizer (P₀ : Set S)).index = 1 := by rw [htop, Subgroup.index_top]
      rw [Sylow.card_eq_index_normalizer P₀] at hge2; omega
    have hge8 : 8 ≤ Nat.card (Sylow 3 S) := by
      rw [Sylow.card_eq_index_normalizer P₀]
      exact proper_index_ge_eight hnc hcard _ hN_ne
    set c := Nat.card (Sylow 3 S); have hmod' : c % 3 = 1 := hmod
    interval_cases c <;> omega
  have hN3_card : ∀ P : Sylow 3 S, Nat.card (Subgroup.normalizer (P : Set S)) = 18 := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 28 := (Sylow.card_eq_index_normalizer P).symm.trans hn3_eq28
    have hm := N.index_mul_card
    rw [hN_idx, hcard] at hm; change Nat.card N = 18; omega
  -- 2) Sylow 7-subgroups: `|P7| = 7`, `n_7 = 36`, `|N(P7)| = 14`, `C(P7) = P7`.
  have hP7_card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa [pow_one] using sylow_card_of_eq_pow_mul 7 1 72 (by decide) (by decide) (by decide) hcard P
  have hn7_eq36 : Nat.card (Sylow 7 S) = 36 := by
    have hge2 := two_le_card_sylow hnc (by decide : Nat.Prime 7) (by rw [hcard]; decide)
    let P₀ : Sylow 7 S := Classical.arbitrary _
    have hP₀_idx : P₀.toSubgroup.index = 72 := by
      have hm := P₀.toSubgroup.index_mul_card
      change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
      rw [hP7_card P₀, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 7 S) ∣ 72 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hmod : Nat.card (Sylow 7 S) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 S
    have hle : Nat.card (Sylow 7 S) ≤ 72 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 7 S) = 8 ∨ Nat.card (Sylow 7 S) = 36 := by
      set c := Nat.card (Sylow 7 S); have hmod' : c % 7 = 1 := hmod
      interval_cases c <;> omega
    rcases hcases with h8 | h36
    · exfalso
      -- Rule out `n_7 = 8`: `|N(P₀)| = 63`, so `21 ∣ |C(P₀)|`, giving `y ∈ C(P₀)` of order 3,
      -- which commutes with the 7-cycle `P₀` on `Sylow 7 S \ {P₀}`, forcing `y ∈ P₀`!
      let N7 := Subgroup.normalizer (P₀ : Set S)
      have hN7_idx : N7.index = 8 := (Sylow.card_eq_index_normalizer P₀).symm.trans h8
      have hN7_card : Nat.card N7 = 63 := by
        have hm := N7.index_mul_card; rw [hN7_idx, hcard] at hm; omega
      -- `C(P₀)` has index dividing `|MulAut P₀| = 6` in `N7`, so `21 ∣ |C(P₀)|`!
      have hcyc7 : IsCyclic P₀.toSubgroup := isCyclic_of_prime_card (hP7_card P₀)
      obtain ⟨g₀, hg₀_gen⟩ := hcyc7.exists_generator
      have hg₀_ord : orderOf (g₀ : S) = 7 := by
        have h1 : orderOf g₀ = 7 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg₀_gen, hP7_card P₀]
        exact (orderOf_injective P₀.toSubgroup.subtype Subtype.val_injective g₀).trans h1
      -- Action of `N7` on `P₀ \ {1}` (6 elements) by conjugation gives hom `N7 →* Equiv.Perm {x : P₀ // x ≠ 1}`
      -- Actually simpler: `3 ∣ 63` -> pick `P3_N : Sylow 3 N7` (order 9); map `P3_N` to `Aut(P₀)` has kernel of card ≥ 3!
      let _ : Finite (Sylow 3 N7) := finite_sylow N7 3
      let Q3 : Sylow 3 N7 := Classical.arbitrary _
      have hQ3_card : Nat.card Q3 = 9 :=
        sylow_card_of_eq_pow_mul 3 2 7 (by decide) (by decide) (by decide) hN7_card Q3
      -- Map `q ∈ Q3` to `q * g₀ * q⁻¹ ∈ P₀ \ {1}` (card 6 < 9 -> pigeonhole gives two distinct `q₁, q₂` with same image!)
      let fconj (q : Q3.toSubgroup) : {x : P₀.toSubgroup // x.1 ≠ 1} :=
        ⟨⟨q.1.1 * (g₀ : S) * q.1.1⁻¹, (Subgroup.mem_normalizer_iff.mp q.1.2 (g₀ : S)).mp g₀.2⟩, by
          intro h1
          dsimp only at h1
          have hg1 : (g₀ : S) = 1 := by
            calc (g₀ : S) = q.1.1⁻¹ * (q.1.1 * (g₀ : S) * q.1.1⁻¹) * q.1.1 := by group
              _ = q.1.1⁻¹ * 1 * q.1.1 := by rw [h1]
              _ = 1 := by group
          rw [hg1, orderOf_one] at hg₀_ord; omega⟩
      have hcard_cod : Fintype.card {x : P₀.toSubgroup // x.1 ≠ 1} = 6 := by
        have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : P₀.toSubgroup => x.1 = 1))
        have h1 : Fintype.card {x : P₀.toSubgroup // x.1 = 1} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, P₀.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
        have hP0' : Fintype.card P₀.toSubgroup = 7 := by rw [← Nat.card_eq_fintype_card]; exact hP7_card P₀
        rw [Fintype.card_sum, h1, hP0'] at hsum
        change 1 + Fintype.card {x : P₀.toSubgroup // x.1 ≠ 1} = 7 at hsum; omega
      have hlt_card : Fintype.card {x : P₀.toSubgroup // x.1 ≠ 1} < Fintype.card Q3.toSubgroup := by
        rw [hcard_cod, ← Nat.card_eq_fintype_card, hQ3_card]; decide
      obtain ⟨q₁, q₂, hq12_ne, hq12_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt fconj hlt_card
      let y : S := (q₂.1.1)⁻¹ * q₁.1.1
      have hy_ne1 : y ≠ 1 := fun h => hq12_ne (Subtype.ext (Subtype.ext (inv_mul_eq_one.mp (show q₂.1.1⁻¹ * q₁.1.1 = 1 from h)).symm))
      have hy_in_Q3 : (⟨y, N7.mul_mem (N7.inv_mem q₂.1.2) q₁.1.2⟩ : N7) ∈ Q3.toSubgroup :=
        Q3.toSubgroup.mul_mem (Q3.toSubgroup.inv_mem q₂.2) q₁.2
      have hy_ord_dvd9 : orderOf y ∣ 9 := by
        let yQ : Q3.toSubgroup := ⟨⟨y, N7.mul_mem (N7.inv_mem q₂.1.2) q₁.1.2⟩, hy_in_Q3⟩
        have h := orderOf_dvd_card (x := yQ)
        rw [← Nat.card_eq_fintype_card, hQ3_card] at h
        have h_inj : Function.Injective (fun u : Q3.toSubgroup => u.1.1) :=
          fun a b hab => Subtype.ext (Subtype.ext hab)
        have h1 : orderOf y = orderOf yQ :=
          orderOf_injective (N7.subtype.comp Q3.toSubgroup.subtype) h_inj yQ
        rwa [← h1] at h
      have hy_comm_g0 : y * (g₀ : S) = (g₀ : S) * y := by
        have hv : q₁.1.1 * (g₀ : S) * q₁.1.1⁻¹ = q₂.1.1 * (g₀ : S) * q₂.1.1⁻¹ :=
          congrArg (fun u => u.1.1) hq12_eq
        dsimp only [y]
        calc q₂.1.1⁻¹ * q₁.1.1 * (g₀ : S)
            = q₂.1.1⁻¹ * (q₁.1.1 * (g₀ : S) * q₁.1.1⁻¹) * q₁.1.1 := by group
          _ = q₂.1.1⁻¹ * (q₂.1.1 * (g₀ : S) * q₂.1.1⁻¹) * q₁.1.1 := by rw [hv]
          _ = (g₀ : S) * (q₂.1.1⁻¹ * q₁.1.1) := by group
      -- `y` fixes `P₀` and commutes with `P₀`. Action of `P₀` on `Sylow 7 S \ {P₀}` is free (hence transitive)!
      have hP₀_free : ∀ g ∈ P₀.toSubgroup, g ≠ 1 → ∀ Q : Sylow 7 S, g • Q = Q → Q = P₀ := by
        intro g hg hg1 Q hgQ
        have hg_in_NQ : g ∈ Subgroup.normalizer (Q : Set S) := Sylow.smul_eq_iff_mem_normalizer.mp hgQ
        have hNQ_card : Nat.card (Subgroup.normalizer (Q : Set S)) = 63 := by
          have hm := (Subgroup.normalizer (Q : Set S)).index_mul_card
          rw [(Sylow.card_eq_index_normalizer Q).symm.trans h8, hcard] at hm; omega
        have hg_ord7 : orderOf g = 7 := by
          have hd : orderOf g ∣ 7 := by
            have h := orderOf_dvd_card (x := (⟨g, hg⟩ : P₀.toSubgroup))
            rw [← Nat.card_eq_fintype_card, hP7_card P₀] at h
            rwa [← orderOf_injective P₀.toSubgroup.subtype Subtype.val_injective ⟨g, hg⟩] at h
          have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
          have hle := Nat.le_of_dvd (by decide) hd
          have hpos := orderOf_pos g
          set og := orderOf g; interval_cases og <;> omega
        have hP0_eq_z : P₀.toSubgroup = Subgroup.zpowers g :=
          (subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hg) (by rw [Nat.card_zpowers, hg_ord7, hP7_card P₀])).symm
        have hP0_le_NQ : P₀.toSubgroup ≤ Subgroup.normalizer (Q : Set S) :=
          hP0_eq_z ▸ Subgroup.zpowers_le.mpr hg_in_NQ
        -- In `N(Q)` (order 63), `n_7(63) = 1`, so `P₀ = Q`!
        let NQ := Subgroup.normalizer (Q : Set S)
        let _ : Finite (Sylow 7 NQ) := finite_sylow NQ 7
        have hP0_sub_card : Nat.card (P₀.toSubgroup.subgroupOf NQ) = 7 :=
          (Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hP0_le_NQ z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP7_card P₀)
        have hQ_sub_card : Nat.card (Q.toSubgroup.subgroupOf NQ) = 7 :=
          (Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, Q.le_normalizer z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP7_card Q)
        have hP0_sub_pg : IsPGroup 7 (P₀.toSubgroup.subgroupOf NQ) :=
          IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hP0_sub_card)
        have hQ_sub_pg : IsPGroup 7 (Q.toSubgroup.subgroupOf NQ) :=
          IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hQ_sub_card)
        obtain ⟨T₁, hT₁⟩ := hP0_sub_pg.exists_le_sylow
        obtain ⟨T₂, hT₂⟩ := hQ_sub_pg.exists_le_sylow
        have hT₁_card : Nat.card T₁ = 7 := by
          simpa [pow_one] using sylow_card_of_eq_pow_mul 7 1 9 (by decide) (by decide) (by decide) hNQ_card T₁
        have hT₁_idx : T₁.toSubgroup.index = 9 := by
          have hm := T₁.toSubgroup.index_mul_card
          change T₁.toSubgroup.index * Nat.card T₁ = Nat.card NQ at hm
          rw [hT₁_card, hNQ_card] at hm; omega
        have hn7_NQ : Nat.card (Sylow 7 NQ) = 1 := by
          have hd := hT₁_idx ▸ Sylow.card_dvd_index T₁
          have hm := card_sylow_modEq_one 7 NQ
          have hle := Nat.le_of_dvd (by decide) hd
          set c := Nat.card (Sylow 7 NQ); have hmod' : c % 7 = 1 := hm
          interval_cases c <;> omega
        have hsub : Subsingleton (Sylow 7 NQ) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
        have hP0_eq_T1 : P₀.toSubgroup.subgroupOf NQ = T₁.toSubgroup :=
          subgroup_eq_of_le_of_card_eq hT₁ (hP0_sub_card.trans hT₁_card.symm)
        have hQ_eq_T1 : Q.toSubgroup.subgroupOf NQ = T₁.toSubgroup :=
          subgroup_eq_of_le_of_card_eq (hT_eq ▸ hT₂) (hQ_sub_card.trans hT₁_card.symm)
        exact Sylow.ext (Subgroup.ext fun x => by
          constructor
          · intro hx
            have hmem : (⟨x, Q.le_normalizer hx⟩ : NQ) ∈ P₀.toSubgroup.subgroupOf NQ := by
              rw [hP0_eq_T1, ← hQ_eq_T1]; exact hx
            exact hmem
          · intro hx
            have hmem : (⟨x, hP0_le_NQ hx⟩ : NQ) ∈ Q.toSubgroup.subgroupOf NQ := by
              rw [hQ_eq_T1, ← hP0_eq_T1]; exact hx
            exact hmem)
      -- Pick `Q₁ ≠ P₀`. Then `g ↦ g • Q₁` is a bijection `P₀ ≃ {Q : Sylow 7 S // Q ≠ P₀}`!
      have hnt7 : Nontrivial (Sylow 7 S) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h8]; decide)
      obtain ⟨Q₁, hQ₁_ne⟩ := exists_ne P₀
      let orb (g : P₀.toSubgroup) : {Q : Sylow 7 S // Q ≠ P₀} :=
        ⟨g.1 • Q₁, fun heq => hQ₁_ne (by
          have h1 : g.1⁻¹ • (g.1 • Q₁) = g.1⁻¹ • P₀ := congrArg (g.1⁻¹ • ·) heq
          rw [inv_smul_smul] at h1
          have h2 : g.1⁻¹ • P₀ = P₀ := Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem g.2))
          exact h1.trans h2)⟩
      have horb_inj : Function.Injective orb := by
        intro a b hab
        have h1 : (b.1⁻¹ * a.1) • Q₁ = Q₁ := by
          have hab' : a.1 • Q₁ = b.1 • Q₁ := congrArg Subtype.val hab
          rw [mul_smul, hab', inv_smul_smul]
        by_contra hne
        have hba_ne : b.1⁻¹ * a.1 ≠ 1 := fun h => hne (Subtype.ext (inv_mul_eq_one.mp h).symm)
        exact hQ₁_ne (hP₀_free (b.1⁻¹ * a.1) (P₀.toSubgroup.mul_mem (P₀.toSubgroup.inv_mem b.2) a.2) hba_ne Q₁ h1)
      have hcod7 : Fintype.card {Q : Sylow 7 S // Q ≠ P₀} = 7 := by
        have hsum := Fintype.card_congr (Equiv.sumCompl (fun Q : Sylow 7 S => Q = P₀))
        have h1 : Fintype.card {Q : Sylow 7 S // Q = P₀} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨P₀, rfl⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
        have h8' : Fintype.card (Sylow 7 S) = 8 := by rw [← Nat.card_eq_fintype_card]; exact h8
        rw [Fintype.card_sum, h1, h8'] at hsum
        change 1 + Fintype.card {Q : Sylow 7 S // Q ≠ P₀} = 8 at hsum; omega
      have horb_surj : Function.Surjective orb :=
        (Fintype.bijective_iff_injective_and_card orb).mpr
          ⟨horb_inj, by rw [← Nat.card_eq_fintype_card, hP7_card P₀, hcod7]⟩ |>.2
      -- `y • Q₁ ≠ P₀` since `y ∈ N7` fixes `P₀`
      have hy_fix_P0 : y • P₀ = P₀ := Sylow.smul_eq_iff_mem_normalizer.mpr (N7.mul_mem (N7.inv_mem q₂.1.2) q₁.1.2)
      have hyQ₁_ne : y • Q₁ ≠ P₀ := fun heq => hQ₁_ne (by
        have h1 : y⁻¹ • (y • Q₁) = y⁻¹ • P₀ := congrArg (y⁻¹ • ·) heq
        rw [inv_smul_smul] at h1
        have h2 : y⁻¹ • P₀ = P₀ := Sylow.smul_eq_iff_mem_normalizer.mpr (N7.inv_mem (N7.mul_mem (N7.inv_mem q₂.1.2) q₁.1.2))
        exact h1.trans h2)
      obtain ⟨g, hg_eq⟩ := horb_surj ⟨y • Q₁, hyQ₁_ne⟩
      have hgy : g.1 • Q₁ = y • Q₁ := congrArg Subtype.val hg_eq
      -- `g⁻¹ * y` fixes EVERY `Q : Sylow 7 S`!
      have hy_comm_P0 : ∀ h ∈ P₀.toSubgroup, y * h = h * y := by
        intro h hh
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen ⟨h, hh⟩)
        have hh_eq : h = (g₀ : S) ^ r := (congrArg Subtype.val hr).symm
        rw [hh_eq]
        exact (Commute.zpow_right hy_comm_g0 r).eq
      have hfix_all : ∀ Q : Sylow 7 S, (g.1⁻¹ * y) • Q = Q := by
        intro Q
        by_cases hQP : Q = P₀
        · subst hQP
          rw [mul_smul, hy_fix_P0]
          exact Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem g.2))
        · obtain ⟨h, hh⟩ := horb_surj ⟨Q, hQP⟩
          have hQ_eq : h.1 • Q₁ = Q := congrArg Subtype.val hh
          rw [← hQ_eq, mul_smul, ← mul_smul y h.1, hy_comm_P0 h.1 h.2, mul_smul, ← hgy,
              ← mul_smul, ← mul_smul]
          -- `P₀` is cyclic (abelian), so `g⁻¹ * (h * g) = h`!
          have hP0_comm : IsMulCommutative P₀.toSubgroup := inferInstance
          have hgh : g.1⁻¹ * h.1 * g.1 = h.1 := by
            have hc : h.1 * g.1 = g.1 * h.1 := congrArg Subtype.val (hP0_comm.is_comm.comm h g)
            rw [mul_assoc, hc]; group
          exact congrArg (· • Q₁) hgh
      -- Faithful action of simple `S` on `Sylow 7 S` -> `g⁻¹ * y = 1`, so `y = g ∈ P₀` -> `orderOf y ∣ 7` and `∣ 9` -> `y = 1`!
      let φ7 : S →* Equiv.Perm (Sylow 7 S) := MulAction.toPermHom S (Sylow 7 S)
      have hφ7_inj : Function.Injective φ7 := by
        have hker_ne : φ7.ker ≠ ⊤ := by
          intro htop
          have h1 : g₀.1 • Q₁ = Q₁ := by
            have := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top (g₀ : S))
            exact congrFun (congrArg DFunLike.coe this) Q₁
          have hg0_ne1 : (g₀ : S) ≠ 1 := fun h => by rw [h, orderOf_one] at hg₀_ord; omega
          exact hQ₁_ne (hP₀_free g₀ g₀.2 hg0_ne1 Q₁ h1)
        exact (MonoidHom.ker_eq_bot_iff φ7).mp
          ((IsSimpleGroup.eq_bot_or_eq_top_of_normal φ7.ker inferInstance).resolve_right hker_ne)
      have hgy_eq1 : g.1⁻¹ * y = 1 := hφ7_inj (by rw [map_one]; exact Equiv.ext fun Q => hfix_all Q)
      have hy_eq_g : y = g.1 := (inv_mul_eq_one.mp hgy_eq1).symm
      have hy_ord_dvd7 : orderOf y ∣ 7 := by
        rw [hy_eq_g]
        have h := orderOf_dvd_card (x := g)
        rw [← Nat.card_eq_fintype_card, hP7_card P₀] at h
        rwa [← orderOf_injective P₀.toSubgroup.subtype Subtype.val_injective g] at h
      have hy_ord1 : orderOf y = 1 := Nat.dvd_one.mp ((by decide : Nat.Coprime 7 9).gcd_eq_one ▸ Nat.dvd_gcd hy_ord_dvd7 hy_ord_dvd9)
      exact hy_ne1 (orderOf_eq_one_iff.mp hy_ord1)
    · exact h36
  have hN7_card : ∀ P : Sylow 7 S, Nat.card (Subgroup.normalizer (P : Set S)) = 14 := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 36 := (Sylow.card_eq_index_normalizer P).symm.trans hn7_eq36
    have hm := N.index_mul_card
    rw [hN_idx, hcard] at hm; change Nat.card N = 14; omega
  have hC7_eq : ∀ P : Sylow 7 S, Subgroup.centralizer (P : Set S) = P.toSubgroup := by
    intro P
    have hP_comm : IsMulCommutative P.toSubgroup :=
      haveI : IsCyclic P.toSubgroup := isCyclic_of_prime_card (hP7_card P)
      inferInstance
    have hP_le : P.toSubgroup ≤ Subgroup.centralizer (P : Set S) := fun g hg =>
      Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val (hP_comm.is_comm.comm ⟨x, hx⟩ ⟨g, hg⟩)
    have hC_le_N : Subgroup.centralizer (P : Set S) ≤ Subgroup.normalizer (P : Set S) :=
      Subgroup.centralizer_le_normalizer _
    have h7_dvd : 7 ∣ Nat.card (Subgroup.centralizer (P : Set S)) := by
      have h := Subgroup.card_dvd_of_le hP_le
      rwa [show Nat.card P.toSubgroup = 7 from hP7_card P] at h
    have hC_dvd14 : Nat.card (Subgroup.centralizer (P : Set S)) ∣ 14 :=
      hN7_card P ▸ Subgroup.card_dvd_of_le hC_le_N
    have hC_le14 : Nat.card (Subgroup.centralizer (P : Set S)) ≤ 14 := Nat.le_of_dvd (by decide) hC_dvd14
    have hcases : Nat.card (Subgroup.centralizer (P : Set S)) = 7 ∨
        Nat.card (Subgroup.centralizer (P : Set S)) = 14 := by
      set c := Nat.card (Subgroup.centralizer (P : Set S)); interval_cases c <;> omega
    rcases hcases with h7 | h14
    · exact (subgroup_eq_of_le_of_card_eq hP_le ((hP7_card P).trans h7.symm)).symm
    · exfalso
      have hN_eq_C : Subgroup.normalizer (P : Set S) = Subgroup.centralizer (P : Set S) :=
        (subgroup_eq_of_le_of_card_eq hC_le_N (h14.trans (hN7_card P).symm)).symm
      exact false_of_normalizer_le_centralizer hnc (by decide : Nat.Prime 7) P
        (by rw [hP7_card P]; decide) hN_eq_C.le
  -- 3) No subgroup `D` of order 3 can have `|C_S(D)| = 36` with `n_3(C_S(D)) = 4`.
  -- Proof: `⋃ Syl_3 C` has `3 + 4 * 6 = 27` elements, and `D * V` (for `V : Sylow 2 C`, `|V| = 4`)
  -- adds `9` elements outside `⋃ Syl_3 C`, accounting for all `36` elements of `C`.
  -- Hence every 2-element of `C` lies in `V`, so `V` is normal in `C` (`36 ∣ |N_S(V)|`).
  -- Since `|V| = 4`, `V` has index 2 in a Sylow 2-subgroup `P2` of `S` (`8 ∣ |N_S(V)|`),
  -- giving `lcm(36, 8) = 72 ∣ |N_S(V)|`, contradicting `|N_S(V)| ≤ 63`!
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P =>
    sylow_card_of_eq_pow_mul 2 3 63 (by decide) (by decide) (by decide) hcard P
  have hno_cent36 : ∀ (D : Subgroup S), Nat.card D = 3 →
      Nat.card (Subgroup.centralizer (D : Set S)) ≠ 36 := by
    intro D hD3 hC36
    let C := Subgroup.centralizer (D : Set S)
    let _ : Finite (Sylow 2 C) := finite_sylow C 2
    let _ : Finite (Sylow 3 C) := finite_sylow C 3
    let _ : Fintype C := Fintype.ofFinite C
    let _ : Fintype (Sylow 3 C) := Fintype.ofFinite _
    have hD_comm : IsMulCommutative D :=
      haveI : IsCyclic D := isCyclic_of_prime_card hD3
      inferInstance
    have hD_le_C : D ≤ C := fun g hg =>
      Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val (hD_comm.is_comm.comm ⟨x, hx⟩ ⟨g, hg⟩)
    let Q₀ : Sylow 3 C := Classical.arbitrary _
    have hQ₀_card : Nat.card Q₀ = 9 :=
      sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC36 Q₀
    have hQ₀_idx : Q₀.toSubgroup.index = 4 := by
      have hm := Q₀.toSubgroup.index_mul_card
      change Q₀.toSubgroup.index * Nat.card Q₀ = Nat.card C at hm
      rw [hQ₀_card, hC36] at hm; omega
    have hn3_C_dvd : Nat.card (Sylow 3 C) ∣ 4 := hQ₀_idx ▸ Sylow.card_dvd_index Q₀
    have hn3_C_mod : Nat.card (Sylow 3 C) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 C
    have hn3_C_le : Nat.card (Sylow 3 C) ≤ 4 := Nat.le_of_dvd (by decide) hn3_C_dvd
    have hn3_C_cases : Nat.card (Sylow 3 C) = 1 ∨ Nat.card (Sylow 3 C) = 4 := by
      set c := Nat.card (Sylow 3 C); have hmod' : c % 3 = 1 := hn3_C_mod
      interval_cases c <;> omega
    rcases hn3_C_cases with h1 | h4
    · -- If `n_3(C) = 1`, `Q₀` is normal in `C`, so `C ≤ N_S(Q₀.map C.subtype)` -> `36 ≤ 18`!
      let P3_sub : Subgroup S := Q₀.toSubgroup.map C.subtype
      have hP3_sub_card : Nat.card P3_sub = 9 := by
        rw [← hQ₀_card]
        exact (Nat.card_congr (Equiv.ofBijective (fun x : Q₀.toSubgroup => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : P3_sub))
          ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
           fun ⟨_, ⟨u, hu, rfl⟩⟩ => ⟨⟨u, hu⟩, rfl⟩⟩)).symm
      obtain ⟨P3, hP3_le⟩ := (Q₀.isPGroup'.map C.subtype).exists_le_sylow
      have hP3_eq : P3_sub = P3.toSubgroup := subgroup_eq_of_le_of_card_eq hP3_le (hP3_sub_card.trans (hP3_card P3).symm)
      have hNQ₀_top : Subgroup.normalizer (Q₀ : Set C) = ⊤ :=
        Subgroup.index_eq_one.mp ((Sylow.card_eq_index_normalizer Q₀).symm.trans h1)
      have hC_le_NP3 : C ≤ Subgroup.normalizer (P3 : Set S) := by
        intro g hg
        have hg' : (⟨g, hg⟩ : C) ∈ Subgroup.normalizer (Q₀ : Set C) := hNQ₀_top ▸ Subgroup.mem_top _
        refine Subgroup.mem_normalizer_iff.mpr fun x => ?_
        constructor
        · intro hx
          have hx' : x ∈ P3_sub := hP3_eq.symm ▸ hx
          obtain ⟨u, hu, rfl⟩ := hx'
          have hmem : (⟨g, hg⟩ : C) * u * (⟨g, hg⟩ : C)⁻¹ ∈ Q₀.toSubgroup :=
            (Subgroup.mem_normalizer_iff.mp hg' u).mp hu
          exact hP3_eq ▸ ⟨(⟨g, hg⟩ : C) * u * (⟨g, hg⟩ : C)⁻¹, hmem, rfl⟩
        · intro hx
          have hx' : g * x * g⁻¹ ∈ P3_sub := hP3_eq.symm ▸ hx
          obtain ⟨u, hu, hu_eq⟩ := hx'
          have hx_C : x ∈ C := by
            have hgx_C : g * x * g⁻¹ ∈ C := by rw [← hu_eq]; exact u.2
            have h := C.mul_mem (C.mul_mem (C.inv_mem hg) hgx_C) hg
            simpa [mul_assoc] using h
          have hgx_eq : (⟨g, hg⟩ : C) * ⟨x, hx_C⟩ * (⟨g, hg⟩ : C)⁻¹ = u := Subtype.ext hu_eq.symm
          have hmem : (⟨x, hx_C⟩ : C) ∈ Q₀.toSubgroup :=
            (Subgroup.mem_normalizer_iff.mp hg' ⟨x, hx_C⟩).mpr (hgx_eq ▸ hu)
          exact hP3_eq ▸ ⟨⟨x, hx_C⟩, hmem, rfl⟩
      have h36_le18 : 36 ≤ 18 := hC36 ▸ hN3_card P3 ▸ Subgroup.card_le_of_le hC_le_NP3
      omega
    · -- `n_3(C) = 4`: show `V : Sylow 2 C` (`|V| = 4`) is normal in `C` via `27 + 9 = 36`!
      let D_C : Subgroup C := D.subgroupOf C
      have hDC_card : Nat.card D_C = 3 := by
        rw [← hD3]
        exact Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hD_le_C z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hDC_le_Q : ∀ Q : Sylow 3 C, D_C ≤ Q.toSubgroup := by
        intro Q
        -- `D_C` is central in `C`, so normal in `C`, hence contained in every Sylow 3-subgroup of `C`!
        have hDC_pg : IsPGroup 3 D_C := IsPGroup.of_card (n := 1) (by rw [pow_one, hDC_card])
        have hDC_norm : D_C.Normal := ⟨fun x hx g => by
          change (g.1 * x.1 * g.1⁻¹) ∈ D
          have hc : x.1 * g.1 = g.1 * x.1 := Subgroup.mem_centralizer_iff.mp g.2 x.1 hx
          have heq : g.1 * x.1 * g.1⁻¹ = x.1 := by rw [← hc]; group
          rw [heq]; exact hx⟩
        exact hDC_pg.le_sylow_of_normal Q
      -- Count elements of `C` of order dividing 9 (`≥ 3 + 4 * 6 = 27`)
      let E3 : Finset C := Finset.univ.filter (fun u : C => orderOf u ∣ 9)
      have hE3_ge27 : 27 ≤ E3.card := by
        let E3_D : Finset C := Finset.univ.filter (fun u : C => u ∈ D_C)
        let E3_out : Finset C := Finset.univ.filter (fun u : C => orderOf u ∣ 9 ∧ u ∉ D_C)
        have hsub : E3_D ∪ E3_out ⊆ E3 := by
          intro u hu
          simp only [Finset.mem_union, E3_D, E3_out, E3, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rcases hu with huD | ⟨hord, _⟩
          · have hd : orderOf u ∣ 3 := by
              have h := orderOf_dvd_card (x := (⟨u, huD⟩ : D_C))
              rw [← Nat.card_eq_fintype_card, hDC_card] at h
              rwa [← orderOf_injective D_C.subtype Subtype.val_injective ⟨u, huD⟩] at h
            exact dvd_trans hd (by decide)
          · exact hord
        have hdisj : Disjoint E3_D E3_out := Finset.disjoint_left.mpr fun u h1 h2 => by
          simp only [E3_D, E3_out, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.2 h1
        have hE3D_card : E3_D.card = 3 := by
          rw [← hDC_card, Nat.card_eq_fintype_card]
          exact (Fintype.card_subtype (fun u : C => u ∈ D_C)).symm
        have hE3out_ge24 : 24 ≤ E3_out.card := by
          let f : (Σ Q : Sylow 3 C, {u : Q.toSubgroup // u.1 ∉ D_C}) → E3_out := fun ⟨Q, ⟨u, hu⟩⟩ =>
            ⟨u.1, by
              simp only [E3_out, Finset.mem_filter, Finset.mem_univ, true_and]
              have hQ9 : Nat.card Q = 9 :=
                sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC36 Q
              refine ⟨?_, hu⟩
              have h := orderOf_dvd_card (x := u)
              rw [← Nat.card_eq_fintype_card, hQ9] at h
              rwa [← orderOf_injective Q.toSubgroup.subtype Subtype.val_injective u] at h⟩
          have hf_inj : Function.Injective f := by
            rintro ⟨Q₁, ⟨u₁, hu₁⟩⟩ ⟨Q₂, ⟨u₂, hu₂⟩⟩ heq
            have hv : u₁.1 = u₂.1 := congrArg Subtype.val heq
            have hQ12 : Q₁ = Q₂ := by
              by_contra hne
              have hle : D_C ≤ (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C) := le_inf (hDC_le_Q Q₁) (hDC_le_Q Q₂)
              have hQ₁9 : Nat.card Q₁ = 9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC36 Q₁
              have hQ₂9 : Nat.card Q₂ = 9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC36 Q₂
              have hdvd9 : Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C) ∣ 9 := hQ₁9 ▸ Subgroup.card_dvd_of_le inf_le_left
              have hge3 : 3 ≤ Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C) := by
                have h := Subgroup.card_le_of_le hle; rwa [hDC_card] at h
              have hlt9 : Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C) < 9 := by
                by_contra hge9
                have hle9 := Nat.le_of_dvd (by decide) hdvd9
                have h9 : Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C) = 9 := by omega
                have h1 := subgroup_eq_of_le_of_card_eq inf_le_left (h9.trans hQ₁9.symm)
                have h2 := subgroup_eq_of_le_of_card_eq inf_le_right (h9.trans hQ₂9.symm)
                exact hne (Sylow.ext (h1.symm.trans h2))
              have hc3 : Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C) = 3 := by
                set ci := Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C); interval_cases ci <;> omega
              have heq_D : D_C = Q₁.toSubgroup ⊓ Q₂.toSubgroup := subgroup_eq_of_le_of_card_eq hle (hDC_card.trans hc3.symm)
              exact hu₁ (heq_D.symm ▸ (⟨u₁.2, hv ▸ u₂.2⟩ : u₁.1 ∈ (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup C)))
            subst hQ12
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv)))
          have hcard_dom : Fintype.card (Σ Q : Sylow 3 C, {u : Q.toSubgroup // u.1 ∉ D_C}) = 24 := by
            rw [Fintype.card_sigma]
            have hterm : ∀ Q : Sylow 3 C, Fintype.card {u : Q.toSubgroup // u.1 ∉ D_C} = 6 := fun Q => by
              have hQ9 : Nat.card Q = 9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC36 Q
              have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : Q.toSubgroup => u.1 ∈ D_C))
              have h3 : Fintype.card {u : Q.toSubgroup // u.1 ∈ D_C} = 3 := by
                calc Fintype.card {u : Q.toSubgroup // u.1 ∈ D_C}
                    = Fintype.card D_C := Fintype.card_congr
                        { toFun := fun z => ⟨z.1.1, z.2⟩
                          invFun := fun z => ⟨⟨z.1, hDC_le_Q Q z.2⟩, z.2⟩
                          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                  _ = Nat.card D_C := (Nat.card_eq_fintype_card).symm
                  _ = 3 := hDC_card
              have hQ9' : Fintype.card Q.toSubgroup = 9 := by rw [← Nat.card_eq_fintype_card]; exact hQ9
              rw [Fintype.card_sum, h3, hQ9'] at hsum; omega
            simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, h4]
          have hle := Fintype.card_le_of_injective f hf_inj
          rw [hcard_dom, Fintype.card_coe] at hle; exact hle
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hE3D_card] at hle; omega
      -- Pick `V : Sylow 2 C` (`|V| = 4`). Show `V` is normal in `C` (`n_2(C) = 1`)!
      let V : Sylow 2 C := Classical.arbitrary _
      have hV_card : Nat.card V = 4 :=
        sylow_card_of_eq_pow_mul 2 2 9 (by decide) (by decide) (by decide) hC36 V
      -- `D_C × (V \ {1})` injects into `C \ E3` (9 elements), so `C \ E3` has EXACTLY those 9 elements!
      -- Hence every 2-element `x ∈ C \ {1}` (not in `E3`) lies in `V`!
      let Eout : Finset C := Finset.univ.filter (fun u : C => ¬ orderOf u ∣ 9)
      have hEout_le9 : Eout.card ≤ 9 := by
        have hdisj : Disjoint E3 Eout := Finset.disjoint_left.mpr fun u h1 h2 => by
          simp only [E3, Eout, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2 h1
        have hle36 : (E3 ∪ Eout).card ≤ 36 := by
          have h := Finset.card_le_univ (E3 ∪ Eout)
          rwa [← Nat.card_eq_fintype_card, hC36] at h
        rw [Finset.card_union_of_disjoint hdisj] at hle36; omega
      let fDV : D_C × {v : V.toSubgroup // v.1 ≠ 1} → Eout := fun ⟨d, ⟨v, hv⟩⟩ =>
        ⟨d.1 * v.1, by
          simp only [Eout, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcomm : Commute d.1 v.1 := Subtype.ext (Subgroup.mem_centralizer_iff.mp v.1.2 d.1.1 d.2)
          have hd_dvd : orderOf d.1 ∣ 3 := by
            have h := orderOf_dvd_card (x := d); rw [← Nat.card_eq_fintype_card, hDC_card] at h
            rwa [← orderOf_injective D_C.subtype Subtype.val_injective d] at h
          have hv_dvd : orderOf v.1 ∣ 4 := by
            have h := orderOf_dvd_card (x := v); rw [← Nat.card_eq_fintype_card, hV_card] at h
            rwa [← orderOf_injective V.toSubgroup.subtype Subtype.val_injective v] at h
          have hcop : Nat.Coprime (orderOf d.1) (orderOf v.1) :=
            (by decide : Nat.Coprime 3 4).coprime_dvd_left hd_dvd |>.coprime_dvd_right hv_dvd
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop]
          have hv_ne1 : orderOf v.1 ≠ 1 := fun h => hv (orderOf_eq_one_iff.mp h)
          have hv_even : 2 ∣ orderOf v.1 := by
            have hle := Nat.le_of_dvd (by decide) hv_dvd; have hpos := orderOf_pos v.1
            set ov := orderOf v.1; interval_cases ov <;> omega
          intro h9
          have h29 : 2 ∣ 9 := dvd_trans (dvd_mul_of_dvd_right hv_even _) h9
          exact absurd h29 (by decide)⟩
      have hfDV_inj : Function.Injective fDV := by
        rintro ⟨d₁, ⟨v₁, hv₁⟩⟩ ⟨d₂, ⟨v₂, hv₂⟩⟩ heq
        have hmul : d₁.1 * v₁.1 = d₂.1 * v₂.1 := congrArg Subtype.val heq
        have heq_dv : d₂.1⁻¹ * d₁.1 = v₂.1 * v₁.1⁻¹ := by
          calc d₂.1⁻¹ * d₁.1 = d₂.1⁻¹ * (d₁.1 * v₁.1) * v₁.1⁻¹ := by group
            _ = d₂.1⁻¹ * (d₂.1 * v₂.1) * v₁.1⁻¹ := by rw [hmul]
            _ = v₂.1 * v₁.1⁻¹ := by group
        have hord_l : orderOf (d₂.1⁻¹ * d₁.1) ∣ 3 := by
          let z : D_C := ⟨d₂.1⁻¹ * d₁.1, D_C.mul_mem (D_C.inv_mem d₂.2) d₁.2⟩
          have h := orderOf_dvd_card (x := z); rw [← Nat.card_eq_fintype_card, hDC_card] at h
          rwa [← orderOf_injective D_C.subtype Subtype.val_injective z] at h
        have hord_r : orderOf (v₂.1 * v₁.1⁻¹) ∣ 4 := by
          let z : V.toSubgroup := ⟨v₂.1 * v₁.1⁻¹, V.toSubgroup.mul_mem v₂.2 (V.toSubgroup.inv_mem v₁.2)⟩
          have h := orderOf_dvd_card (x := z); rw [← Nat.card_eq_fintype_card, hV_card] at h
          rwa [← orderOf_injective V.toSubgroup.subtype Subtype.val_injective z] at h
        rw [← heq_dv] at hord_r
        have h1 : orderOf (d₂.1⁻¹ * d₁.1) = 1 :=
          Nat.dvd_one.mp ((by decide : Nat.Coprime 3 4).gcd_eq_one ▸ Nat.dvd_gcd hord_l hord_r)
        have hd_eq : d₁ = d₂ := Subtype.ext (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp h1)).symm
        subst hd_eq
        have hv_eq : v₁ = v₂ := Subtype.ext (mul_left_cancel hmul)
        exact Prod.ext rfl (Subtype.ext hv_eq)
      have hdom9 : Fintype.card (D_C × {v : V.toSubgroup // v.1 ≠ 1}) = 9 := by
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hDC_card]
        have hsum := Fintype.card_congr (Equiv.sumCompl (fun v : V.toSubgroup => v.1 = 1))
        have h1 : Fintype.card {v : V.toSubgroup // v.1 = 1} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, V.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
        have hV4' : Fintype.card V.toSubgroup = 4 := by rw [← Nat.card_eq_fintype_card]; exact hV_card
        rw [Fintype.card_sum, h1, hV4'] at hsum
        change 1 + Fintype.card {v : V.toSubgroup // v.1 ≠ 1} = 4 at hsum; omega
      have hEout_eq9 : Eout.card = 9 := by
        have hle := Fintype.card_le_of_injective fDV hfDV_inj
        rw [hdom9, Fintype.card_coe] at hle; omega
      have hfDV_surj : Function.Surjective fDV :=
        (Fintype.bijective_iff_injective_and_card fDV).mpr ⟨hfDV_inj, by rw [hdom9, Fintype.card_coe, hEout_eq9]⟩ |>.2
      -- Therefore `V` is normal in `C`: for any `g : C` and `v ∈ V`, `g * v * g⁻¹ ∈ V`!
      have hV_norm_C : V.toSubgroup.Normal := ⟨fun v hv g => by
        by_cases hv1 : v = 1
        · subst hv1; simp
        · have hv_ord : orderOf (g * v * g⁻¹) ∣ 4 := by
            rw [show g * v * g⁻¹ = (MulAut.conj g) v from rfl, MulEquiv.orderOf_eq]
            have h := orderOf_dvd_card (x := (⟨v, hv⟩ : V.toSubgroup))
            rw [← Nat.card_eq_fintype_card, hV_card] at h
            rwa [← orderOf_injective V.toSubgroup.subtype Subtype.val_injective ⟨v, hv⟩] at h
          have hgv_ne1 : g * v * g⁻¹ ≠ 1 := fun h => hv1 (by
            calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
              _ = g⁻¹ * 1 * g := by rw [h]
              _ = 1 := by group)
          have hgv_mem : g * v * g⁻¹ ∈ Eout := by
            simp only [Eout, Finset.mem_filter, Finset.mem_univ, true_and]
            have hne1 : orderOf (g * v * g⁻¹) ≠ 1 := fun h => hgv_ne1 (orderOf_eq_one_iff.mp h)
            have hle := Nat.le_of_dvd (by decide) hv_ord; have hpos := orderOf_pos (g * v * g⁻¹)
            set o := orderOf (g * v * g⁻¹); interval_cases o <;> omega
          obtain ⟨⟨d, ⟨w, hw⟩⟩, hdw⟩ := hfDV_surj ⟨g * v * g⁻¹, hgv_mem⟩
          have hmul : d.1 * w.1 = g * v * g⁻¹ := congrArg Subtype.val hdw
          have hcomm : Commute d.1 w.1 := Subtype.ext (Subgroup.mem_centralizer_iff.mp w.1.2 d.1.1 d.2)
          have hd_dvd : orderOf d.1 ∣ 3 := by
            have h := orderOf_dvd_card (x := d); rw [← Nat.card_eq_fintype_card, hDC_card] at h
            rwa [← orderOf_injective D_C.subtype Subtype.val_injective d] at h
          have hw_dvd : orderOf w.1 ∣ 4 := by
            have h := orderOf_dvd_card (x := w); rw [← Nat.card_eq_fintype_card, hV_card] at h
            rwa [← orderOf_injective V.toSubgroup.subtype Subtype.val_injective w] at h
          have hcop : Nat.Coprime (orderOf d.1) (orderOf w.1) :=
            (by decide : Nat.Coprime 3 4).coprime_dvd_left hd_dvd |>.coprime_dvd_right hw_dvd
          have hord_mul : orderOf d.1 * orderOf w.1 ∣ 4 := by
            rw [← hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hmul]; exact hv_ord
          have hd_eq1 : d.1 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp
            ((by decide : Nat.Coprime 3 4).gcd_eq_one ▸ Nat.dvd_gcd hd_dvd (dvd_trans (dvd_mul_right _ _) hord_mul)))
          rw [← hmul, hd_eq1, one_mul]; exact w.2⟩
      -- Map `V` to `V_S : Subgroup S` (`|V_S| = 4`): `C ≤ N_S(V_S)` (`36 ∣ |N_S(V_S)|`) and `V_S` has index 2 in some `P2 : Sylow 2 S` (`8 ∣ |N_S(V_S)|`)!
      let V_S : Subgroup S := V.toSubgroup.map C.subtype
      have hVS_card : Nat.card V_S = 4 := by
        rw [← hV_card]
        exact (Nat.card_congr (Equiv.ofBijective (fun x : V.toSubgroup => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : V_S))
          ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
           fun ⟨_, ⟨u, hu, rfl⟩⟩ => ⟨⟨u, hu⟩, rfl⟩⟩)).symm
      have hC_le_NVS : C ≤ Subgroup.normalizer (V_S : Set S) := by
        intro g hg
        refine Subgroup.mem_normalizer_iff.mpr fun x => ?_
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨⟨g, hg⟩ * u * (⟨g, hg⟩ : C)⁻¹, hV_norm_C.conj_mem u hu ⟨g, hg⟩, rfl⟩
        · rintro ⟨u, hu, hu_eq⟩
          have hx_C : x ∈ C := by
            have hgx_C : g * x * g⁻¹ ∈ C := by rw [← hu_eq]; exact u.2
            have h := C.mul_mem (C.mul_mem (C.inv_mem hg) hgx_C) hg
            simpa [mul_assoc] using h
          have hmem : (⟨g, hg⟩ : C)⁻¹ * u * ⟨g, hg⟩ ∈ V.toSubgroup := by
            have h := hV_norm_C.conj_mem u hu (⟨g, hg⟩ : C)⁻¹
            simpa using h
          exact ⟨(⟨g, hg⟩ : C)⁻¹ * u * ⟨g, hg⟩, hmem, by change g⁻¹ * u.1 * g = x; rw [show u.1 = g * x * g⁻¹ from hu_eq]; group⟩
      obtain ⟨P2, hVS_le_P2⟩ := (V.isPGroup'.map C.subtype).exists_le_sylow
      have hP2_le_NVS : P2.toSubgroup ≤ Subgroup.normalizer (V_S : Set S) := by
        let V_P2 : Subgroup P2.toSubgroup := V_S.subgroupOf P2.toSubgroup
        have hVP2_card : Nat.card V_P2 = 4 := by
          rw [← hVS_card]
          exact Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hVS_le_P2 z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hVP2_idx : V_P2.index = 2 := by
          have hm := V_P2.index_mul_card
          rw [hVP2_card, show Nat.card P2.toSubgroup = 8 from hP2_card P2] at hm; omega
        have hVP2_norm : V_P2.Normal := Subgroup.normal_of_index_eq_two hVP2_idx
        intro g hg
        refine Subgroup.mem_normalizer_iff.mpr fun x => ?_
        constructor
        · intro hx
          exact hVP2_norm.conj_mem ⟨x, hVS_le_P2 hx⟩ hx ⟨g, hg⟩
        · intro hx
          have hx_P2 : x ∈ P2.toSubgroup := by
            have h := P2.toSubgroup.mul_mem (P2.toSubgroup.mul_mem (P2.toSubgroup.inv_mem hg) (hVS_le_P2 hx)) hg
            simpa [mul_assoc] using h
          have h := hVP2_norm.conj_mem ⟨g * x * g⁻¹, hVS_le_P2 hx⟩ hx (⟨g, hg⟩ : P2.toSubgroup)⁻¹
          have h' : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ V_S := h
          have heq : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
          rwa [heq] at h'
      have h36_dvd : 36 ∣ Nat.card (Subgroup.normalizer (V_S : Set S)) :=
        hC36 ▸ Subgroup.card_dvd_of_le hC_le_NVS
      have h8_dvd : 8 ∣ Nat.card (Subgroup.normalizer (V_S : Set S)) :=
        hP2_card P2 ▸ Subgroup.card_dvd_of_le hP2_le_NVS
      have h72_dvd : 72 ∣ Nat.card (Subgroup.normalizer (V_S : Set S)) := by
        simpa [show Nat.lcm 36 8 = 72 by decide] using Nat.lcm_dvd h36_dvd h8_dvd
      have hNVS_ne_top : Subgroup.normalizer (V_S : Set S) ≠ ⊤ := by
        intro htop
        have hnorm : V_S.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal V_S hnorm with hbot | hV_top
        · rw [hbot, Subgroup.card_bot] at hVS_card; omega
        · rw [hV_top, Subgroup.card_top, hcard] at hVS_card; omega
      have hle63 := proper_card_le_63 hnc hcard _ hNVS_ne_top
      have hge72 := Nat.le_of_dvd Nat.card_pos h72_dvd
      omega
  -- 4) Distinct Sylow 3-subgroups intersect trivially!
  have hP3_disj : ∀ P Q : Sylow 3 S, P ≠ Q → (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = ⊥ := by
    intro P Q hPQ
    by_contra hne_bot
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hD_dvd9 : Nat.card D ∣ 9 := hP3_card P ▸ Subgroup.card_dvd_of_le inf_le_left
    have hD_gt1 : 1 < Nat.card D := by
      by_contra hle1
      have h1 : Nat.card D = 1 := le_antisymm (by omega) Nat.card_pos
      exact hne_bot (subgroup_eq_of_le_of_card_eq bot_le (by rw [Subgroup.card_bot, h1])).symm
    have hD_lt9 : Nat.card D < 9 := by
      by_contra hge9
      have hle9 := Nat.le_of_dvd (by decide) hD_dvd9
      have h9 : Nat.card D = 9 := by omega
      exact hPQ (Sylow.ext ((subgroup_eq_of_le_of_card_eq inf_le_left (h9.trans (hP3_card P).symm)).symm.trans
        (subgroup_eq_of_le_of_card_eq inf_le_right (h9.trans (hP3_card Q).symm))))
    have hD3 : Nat.card D = 3 := by set cd := Nat.card D; interval_cases cd <;> omega
    let CD := Subgroup.centralizer (D : Set S)
    have hP_le_CD : P.toSubgroup ≤ CD := fun g hg =>
      Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val ((hP3_comm P).is_comm.comm ⟨x, hx.1⟩ ⟨g, hg⟩)
    have hQ_le_CD : Q.toSubgroup ≤ CD := fun g hg =>
      Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val ((hP3_comm Q).is_comm.comm ⟨x, hx.2⟩ ⟨g, hg⟩)
    have hCD_ne_top : CD ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp
        (top_unique (htop ▸ Subgroup.centralizer_le_normalizer (D : Set S)))
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hD3; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hD3; omega
    have h9_dvd : 9 ∣ Nat.card CD := hP3_card P ▸ Subgroup.card_dvd_of_le hP_le_CD
    have hCD_gt9 : 9 < Nat.card CD := by
      by_contra hle9
      have h9 : Nat.card CD = 9 := le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h9_dvd)
      exact hPQ (Sylow.ext ((subgroup_eq_of_le_of_card_eq hP_le_CD ((hP3_card P).trans h9.symm)).trans
        (subgroup_eq_of_le_of_card_eq hQ_le_CD ((hP3_card Q).trans h9.symm)).symm))
    have hCD_le63 : Nat.card CD ≤ 63 := proper_card_le_63 hnc hcard CD hCD_ne_top
    have hCD_dvd : Nat.card CD ∣ 504 := hcard ▸ CD.card_subgroup_dvd_card
    have hCD_cases : Nat.card CD = 18 ∨ Nat.card CD = 36 ∨ Nat.card CD = 63 := by
      set c := Nat.card CD; interval_cases c <;> omega
    rcases hCD_cases with h18 | h36 | h63
    · -- `|CD| = 18`: `n_3(18) = 1`, impossible since `P ≠ Q ≤ CD`!
      let _ : Finite (Sylow 3 CD) := finite_sylow CD 3
      have hP_sub_card : Nat.card (P.toSubgroup.subgroupOf CD) = 9 :=
        (Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hP_le_CD z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP3_card P)
      have hQ_sub_card : Nat.card (Q.toSubgroup.subgroupOf CD) = 9 :=
        (Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hQ_le_CD z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP3_card Q)
      have hP_pg : IsPGroup 3 (P.toSubgroup.subgroupOf CD) := IsPGroup.of_card (n := 2) (by rw [show 3 ^ 2 = 9 by decide]; exact hP_sub_card)
      have hQ_pg : IsPGroup 3 (Q.toSubgroup.subgroupOf CD) := IsPGroup.of_card (n := 2) (by rw [show 3 ^ 2 = 9 by decide]; exact hQ_sub_card)
      obtain ⟨T₁, h1⟩ := hP_pg.exists_le_sylow
      obtain ⟨T₂, h2⟩ := hQ_pg.exists_le_sylow
      have hT₁_card : Nat.card T₁ = 9 := sylow_card_of_eq_pow_mul 3 2 2 (by decide) (by decide) (by decide) h18 T₁
      have hT₁_idx : T₁.toSubgroup.index = 2 := by
        have hm := T₁.toSubgroup.index_mul_card
        change T₁.toSubgroup.index * Nat.card T₁ = Nat.card CD at hm
        rw [hT₁_card, h18] at hm; omega
      have hn3_18 : Nat.card (Sylow 3 CD) = 1 := by
        have hd := hT₁_idx ▸ Sylow.card_dvd_index T₁
        have hm := card_sylow_modEq_one 3 CD
        have hle := Nat.le_of_dvd (by decide) hd
        set c := Nat.card (Sylow 3 CD); have hmod' : c % 3 = 1 := hm
        interval_cases c <;> omega
      have hsub : Subsingleton (Sylow 3 CD) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
      have h1_eq : P.toSubgroup.subgroupOf CD = T₁.toSubgroup := subgroup_eq_of_le_of_card_eq h1 (hP_sub_card.trans hT₁_card.symm)
      have h2_eq : Q.toSubgroup.subgroupOf CD = T₁.toSubgroup := subgroup_eq_of_le_of_card_eq (hT_eq ▸ h2) (hQ_sub_card.trans hT₁_card.symm)
      exact hPQ (Sylow.ext (Subgroup.ext fun x => by
        constructor
        · intro hx
          have hmem : (⟨x, hP_le_CD hx⟩ : CD) ∈ Q.toSubgroup.subgroupOf CD := by
            rw [h2_eq, ← h1_eq]; exact hx
          exact hmem
        · intro hx
          have hmem : (⟨x, hQ_le_CD hx⟩ : CD) ∈ P.toSubgroup.subgroupOf CD := by
            rw [h1_eq, ← h2_eq]; exact hx
          exact hmem))
    · exact hno_cent36 D hD3 h36
    · -- `|CD| = 63`: `7 ∣ |CD|` -> `CD` contains a Sylow 7-subgroup `R`, so `D ≤ C(R) = R`, impossible (`3 ∤ 7`)!
      let _ : Fintype CD := Fintype.ofFinite CD
      have h7_CD : 7 ∣ Fintype.card CD := by rw [← Nat.card_eq_fintype_card, h63]; decide
      obtain ⟨r₀, hr₀_ord⟩ := exists_prime_orderOf_dvd_card 7 h7_CD
      have hr_ord : orderOf r₀.1 = 7 := (orderOf_injective CD.subtype Subtype.val_injective r₀).trans hr₀_ord
      obtain ⟨R, hR_le⟩ := (IsPGroup.of_card (n := 1) (p := 7) (G := Subgroup.zpowers r₀.1) (by rw [pow_one, Nat.card_zpowers, hr_ord])).exists_le_sylow
      have hR_eq : Subgroup.zpowers r₀.1 = R.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hR_le (by rw [Nat.card_zpowers, hr_ord, hP7_card R])
      have hD_le_CR : D ≤ Subgroup.centralizer (R : Set S) := by
        intro d hd; rw [Subgroup.mem_centralizer_iff]; intro x hx
        have hx : x ∈ Subgroup.zpowers r₀.1 := hR_eq.symm ▸ (show x ∈ R.toSubgroup from hx)
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hc : d * r₀.1 = r₀.1 * d := Subgroup.mem_centralizer_iff.mp r₀.2 d hd
        exact (Commute.zpow_left hc.symm m).eq
      rw [hC7_eq R] at hD_le_CR
      have h3_dvd7 : 3 ∣ 7 := hD3 ▸ hP7_card R ▸ Subgroup.card_dvd_of_le hD_le_CR
      exact absurd h3_dvd7 (by decide)
  -- 5) Account for `1 + 216 + 224 = 441` elements -> at most `63` remaining elements!
  let A_rem : Finset S := Finset.univ.filter (fun g : S => g ≠ 1 ∧ ¬ orderOf g ∣ 9 ∧ orderOf g ≠ 7)
  have hArem_le63 : A_rem.card ≤ 63 := by
    let A1 : Finset S := Finset.univ.filter (fun g : S => g = 1)
    let A3 : Finset S := Finset.univ.filter (fun g : S => g ≠ 1 ∧ orderOf g ∣ 9)
    let A7 : Finset S := Finset.univ.filter (fun g : S => orderOf g = 7)
    have hA1 : A1.card = 1 := by
      have : A1 = {1} := by ext g; simp [A1]
      rw [this, Finset.card_singleton]
    have hA3 : 224 ≤ A3.card := by
      let f : (Σ P : Sylow 3 S, {u : P.toSubgroup // u.1 ≠ 1}) → A3 := fun ⟨P, ⟨u, hu⟩⟩ =>
        ⟨u.1, by
          simp only [A3, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hu, ?_⟩
          have h := orderOf_dvd_card (x := u); rw [← Nat.card_eq_fintype_card, hP3_card P] at h
          rwa [← orderOf_injective P.toSubgroup.subtype Subtype.val_injective u] at h⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨P₁, ⟨u₁, hu₁⟩⟩ ⟨P₂, ⟨u₂, hu₂⟩⟩ heq
        have hv : u₁.1 = u₂.1 := congrArg Subtype.val heq
        have hP12 : P₁ = P₂ := by
          by_contra hne
          have hmem : u₁.1 ∈ (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup S) := ⟨u₁.2, hv ▸ u₂.2⟩
          rw [hP3_disj P₁ P₂ hne] at hmem; exact hu₁ hmem
        subst hP12
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv)))
      have hdom : Fintype.card (Σ P : Sylow 3 S, {u : P.toSubgroup // u.1 ≠ 1}) = 224 := by
        rw [Fintype.card_sigma]
        have hterm : ∀ P : Sylow 3 S, Fintype.card {u : P.toSubgroup // u.1 ≠ 1} = 8 := fun P => by
          have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : P.toSubgroup => u.1 = 1))
          have h1 : Fintype.card {u : P.toSubgroup // u.1 = 1} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, P.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
          have hP3' : Fintype.card P.toSubgroup = 9 := by rw [← Nat.card_eq_fintype_card]; exact hP3_card P
          rw [Fintype.card_sum, h1, hP3'] at hsum
          change 1 + Fintype.card {u : P.toSubgroup // u.1 ≠ 1} = 9 at hsum; omega
        simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn3_eq28]
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [hdom, Fintype.card_coe] at hle; exact hle
    have hA7 : 216 ≤ A7.card := by
      let f : (Σ Q : Sylow 7 S, {u : Q.toSubgroup // u.1 ≠ 1}) → A7 := fun ⟨Q, ⟨u, hu⟩⟩ =>
        ⟨u.1, by
          simp only [A7, Finset.mem_filter, Finset.mem_univ, true_and]
          have hd : orderOf u.1 ∣ 7 := by
            have h := orderOf_dvd_card (x := u); rw [← Nat.card_eq_fintype_card, hP7_card Q] at h
            rwa [← orderOf_injective Q.toSubgroup.subtype Subtype.val_injective u] at h
          have hne1 : orderOf u.1 ≠ 1 := fun h => hu (orderOf_eq_one_iff.mp h)
          have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos u.1
          set o := orderOf u.1; interval_cases o <;> omega⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨Q₁, ⟨u₁, hu₁⟩⟩ ⟨Q₂, ⟨u₂, hu₂⟩⟩ heq
        have hv : u₁.1 = u₂.1 := congrArg Subtype.val heq
        have hQ12 : Q₁ = Q₂ := by
          have ho : orderOf u₁.1 = 7 := by
            have hd : orderOf u₁.1 ∣ 7 := by
              have h := orderOf_dvd_card (x := u₁); rw [← Nat.card_eq_fintype_card, hP7_card Q₁] at h
              rwa [← orderOf_injective Q₁.toSubgroup.subtype Subtype.val_injective u₁] at h
            have hne1 : orderOf u₁.1 ≠ 1 := fun h => hu₁ (orderOf_eq_one_iff.mp h)
            have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos u₁.1
            set o := orderOf u₁.1; interval_cases o <;> omega
          have h1 := subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr u₁.2) (by rw [Nat.card_zpowers, ho, hP7_card Q₁])
          have h2 := subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr (hv ▸ u₂.2)) (by rw [Nat.card_zpowers, ho, hP7_card Q₂])
          exact Sylow.ext (h1.symm.trans h2)
        subst hQ12
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv)))
      have hdom : Fintype.card (Σ Q : Sylow 7 S, {u : Q.toSubgroup // u.1 ≠ 1}) = 216 := by
        rw [Fintype.card_sigma]
        have hterm : ∀ Q : Sylow 7 S, Fintype.card {u : Q.toSubgroup // u.1 ≠ 1} = 6 := fun Q => by
          have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : Q.toSubgroup => u.1 = 1))
          have h1 : Fintype.card {u : Q.toSubgroup // u.1 = 1} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, Q.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
          have hQ7' : Fintype.card Q.toSubgroup = 7 := by rw [← Nat.card_eq_fintype_card]; exact hP7_card Q
          rw [Fintype.card_sum, h1, hQ7'] at hsum
          change 1 + Fintype.card {u : Q.toSubgroup // u.1 ≠ 1} = 7 at hsum; omega
        simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn7_eq36]
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [hdom, Fintype.card_coe] at hle; exact hle
    have hd13 : Disjoint A1 A3 := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.1 h1
    have hd13_7 : Disjoint (A1 ∪ A3) A7 := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A3, A7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | ⟨_, h9⟩
      · rw [orderOf_one] at h2; omega
      · rw [h2] at h9; exact absurd h9 (by decide)
    have hd137_r : Disjoint (A1 ∪ A3 ∪ A7) A_rem := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A3, A7, A_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (rfl | ⟨_, h9⟩) | h7
      · exact h2.1 rfl
      · exact h2.2.1 h9
      · exact h2.2.2 h7
    have hle504 : (A1 ∪ A3 ∪ A7 ∪ A_rem).card ≤ 504 := by
      have h := Finset.card_le_univ (A1 ∪ A3 ∪ A7 ∪ A_rem)
      rwa [← Nat.card_eq_fintype_card, hcard] at h
    rw [Finset.card_union_of_disjoint hd137_r, Finset.card_union_of_disjoint hd13_7,
        Finset.card_union_of_disjoint hd13] at hle504
    omega
  -- Helper: conjugacy class of any `g ∈ A_rem` lies in `A_rem`, so `|S : C(g)| ≤ 63`, hence `8 ≤ |C(g)|`!
  have hcent_rem_ge8 : ∀ g : S, g ∈ A_rem → 8 ≤ Nat.card (Subgroup.centralizer ({g} : Set S)) := by
    intro g hg
    let C := Subgroup.centralizer ({g} : Set S)
    let f : S ⧸ C → A_rem := Quotient.lift (fun a : S => (⟨a * g * a⁻¹, by
      simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hord : orderOf (a * g * a⁻¹) = orderOf g := by
        rw [show a * g * a⁻¹ = (MulAut.conj a) g from rfl, MulEquiv.orderOf_eq]
      refine ⟨fun h => hg.1 (by
        calc g = a⁻¹ * (a * g * a⁻¹) * a := by group
          _ = a⁻¹ * 1 * a := by rw [h]
          _ = 1 := by group),
        hord ▸ hg.2.1, hord ▸ hg.2.2⟩⟩ : A_rem))
      (fun a b hab => by
        apply Subtype.ext
        have hmem : a⁻¹ * b ∈ C := QuotientGroup.leftRel_apply.mp hab
        have hcomm : g * (a⁻¹ * b) = (a⁻¹ * b) * g := Subgroup.mem_centralizer_iff.mp hmem g (Set.mem_singleton g)
        calc a * g * a⁻¹ = a * (a⁻¹ * b * g * (a⁻¹ * b)⁻¹) * a⁻¹ := by rw [← hcomm]; group
          _ = b * g * b⁻¹ := by group)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq : a * g * a⁻¹ = b * g * b⁻¹ := congrArg Subtype.val hq
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_centralizer_iff]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]
      calc g * (a⁻¹ * b) = a⁻¹ * (a * g * a⁻¹) * b := by group
        _ = a⁻¹ * (b * g * b⁻¹) * b := by rw [heq]
        _ = (a⁻¹ * b) * g := by group
    have hidx_le63 : C.index ≤ 63 := by
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, Fintype.card_coe] at hle
      exact hle.trans hArem_le63
    have hm := C.index_mul_card
    rw [hcard] at hm
    have hle63 : C.index * Nat.card C ≤ 63 * Nat.card C := Nat.mul_le_mul_right _ hidx_le63
    rw [hm] at hle63; change 8 ≤ Nat.card C; omega
  -- 6) No element of order 6 exists in `S`, and every involution has `|C(t)| = 8`, so EVERY `g ∈ A_rem` is an involution!
  have hno_ord6 : ∀ g : S, orderOf g ≠ 6 := by
    intro g hg6
    have hg_rem : g ∈ A_rem := by
      simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => by rw [h, orderOf_one] at hg6; omega, by rw [hg6]; decide, by omega⟩
    have hCg_ge8 := hcent_rem_ge8 g hg_rem
    -- `g ^ 2` has order 3, let `D = ⟨g ^ 2⟩` (`|D| = 3`); `C(g) ≤ C(D)` and `6 ∣ |C(g)|`, so `|C(g)| ≥ 12`!
    have hg2_ord : orderOf (g ^ 2) = 3 := by rw [orderOf_pow (x := g) (n := 2), hg6]; decide
    let D := Subgroup.zpowers (g ^ 2)
    have hD3 : Nat.card D = 3 := by rw [Nat.card_zpowers, hg2_ord]
    have hCg_le_CD : Subgroup.centralizer ({g} : Set S) ≤ Subgroup.centralizer (D : Set S) := by
      intro x hx
      have hcomm : g * x = x * g := Subgroup.mem_centralizer_iff.mp hx g (Set.mem_singleton g)
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact (Commute.zpow_left (Commute.pow_left hcomm 2) r).eq
    obtain ⟨P3, hD_le_P3⟩ := (IsPGroup.of_card (n := 1) (p := 3) (G := D) (by rw [pow_one, hD3])).exists_le_sylow
    have hP3_le_CD : P3.toSubgroup ≤ Subgroup.centralizer (D : Set S) := fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun y hy => congrArg Subtype.val ((hP3_comm P3).is_comm.comm ⟨y, hD_le_P3 hy⟩ ⟨x, hx⟩)
    have h6_dvd_Cg : 6 ∣ Nat.card (Subgroup.centralizer ({g} : Set S)) := by
      have hle : Subgroup.zpowers g ≤ Subgroup.centralizer ({g} : Set S) := Subgroup.zpowers_le.mpr
        (Subgroup.mem_centralizer_iff.mpr fun _ h => by rw [Set.mem_singleton_iff.mp h])
      exact (by rw [Nat.card_zpowers, hg6] : Nat.card (Subgroup.zpowers g) = 6) ▸ Subgroup.card_dvd_of_le hle
    have h9_dvd_CD : 9 ∣ Nat.card (Subgroup.centralizer (D : Set S)) := hP3_card P3 ▸ Subgroup.card_dvd_of_le hP3_le_CD
    have h6_dvd_CD : 6 ∣ Nat.card (Subgroup.centralizer (D : Set S)) := dvd_trans h6_dvd_Cg (Subgroup.card_dvd_of_le hCg_le_CD)
    have h18_dvd_CD : 18 ∣ Nat.card (Subgroup.centralizer (D : Set S)) := by
      simpa [show Nat.lcm 9 6 = 18 by decide] using Nat.lcm_dvd h9_dvd_CD h6_dvd_CD
    have hCD_ne_top : Subgroup.centralizer (D : Set S) ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp
        (top_unique (htop ▸ Subgroup.centralizer_le_normalizer (D : Set S)))
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hD3; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hD3; omega
    have hCD_le63 := proper_card_le_63 hnc hcard _ hCD_ne_top
    have hCD_dvd504 : Nat.card (Subgroup.centralizer (D : Set S)) ∣ 504 := hcard ▸ (Subgroup.centralizer (D : Set S)).card_subgroup_dvd_card
    have hCD_ne36 := hno_cent36 D hD3
    have hCD_eq18 : Nat.card (Subgroup.centralizer (D : Set S)) = 18 := by
      set c := Nat.card (Subgroup.centralizer (D : Set S)); interval_cases c <;> omega
    -- Since `6 ∣ |C(g)|`, `8 ≤ |C(g)|`, and `|C(g)| ∣ |C(D)| = 18`, we get `|C(g)| = 18`, so `C(g) = C(D)`!
    have hCg_dvd18 : Nat.card (Subgroup.centralizer ({g} : Set S)) ∣ 18 :=
      hCD_eq18 ▸ Subgroup.card_dvd_of_le hCg_le_CD
    have hCg_eq18 : Nat.card (Subgroup.centralizer ({g} : Set S)) = 18 := by
      have hle18 := Nat.le_of_dvd (by decide) hCg_dvd18
      set c := Nat.card (Subgroup.centralizer ({g} : Set S)); interval_cases c <;> omega
    have hCg_eq_CD : Subgroup.centralizer ({g} : Set S) = Subgroup.centralizer (D : Set S) :=
      subgroup_eq_of_le_of_card_eq hCg_le_CD (hCg_eq18.trans hCD_eq18.symm)
    -- Thus `P3 ≤ C(D) = C(g)`, so `g ∈ C(P3)`, so `18 ∣ |C(P3)| = |N(P3)|` -> `false_of_normalizer_le_centralizer`!
    have hg_in_CP3 : g ∈ Subgroup.centralizer (P3 : Set S) := by
      rw [Subgroup.mem_centralizer_iff]; intro x hx
      have hx' : x ∈ Subgroup.centralizer ({g} : Set S) := hCg_eq_CD.symm ▸ hP3_le_CD hx
      exact (Subgroup.mem_centralizer_iff.mp hx' g (Set.mem_singleton g)).symm
    have hP3_le_CP3 : P3.toSubgroup ≤ Subgroup.centralizer (P3 : Set S) := fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun y hy => congrArg Subtype.val ((hP3_comm P3).is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
    have h9_CP3 : 9 ∣ Nat.card (Subgroup.centralizer (P3 : Set S)) := hP3_card P3 ▸ Subgroup.card_dvd_of_le hP3_le_CP3
    have h6_CP3 : 6 ∣ Nat.card (Subgroup.centralizer (P3 : Set S)) :=
      (by rw [Nat.card_zpowers, hg6] : Nat.card (Subgroup.zpowers g) = 6) ▸ Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hg_in_CP3)
    have h18_CP3 : 18 ∣ Nat.card (Subgroup.centralizer (P3 : Set S)) := by
      simpa [show Nat.lcm 9 6 = 18 by decide] using Nat.lcm_dvd h9_CP3 h6_CP3
    have hCP3_le_NP3 : Subgroup.centralizer (P3 : Set S) ≤ Subgroup.normalizer (P3 : Set S) :=
      Subgroup.centralizer_le_normalizer _
    have hCP3_eq18 : Nat.card (Subgroup.centralizer (P3 : Set S)) = 18 :=
      le_antisymm ((Subgroup.card_le_of_le hCP3_le_NP3).trans (hN3_card P3).le) (Nat.le_of_dvd Nat.card_pos h18_CP3)
    have hNP3_eq_CP3 : Subgroup.normalizer (P3 : Set S) = Subgroup.centralizer (P3 : Set S) :=
      (subgroup_eq_of_le_of_card_eq hCP3_le_NP3 (hCP3_eq18.trans (hN3_card P3).symm)).symm
    exact false_of_normalizer_le_centralizer hnc (by decide : Nat.Prime 3) P3 (by rw [hP3_card P3]; decide) hNP3_eq_CP3.le
  -- Every involution `t` has `|C(t)| = 8`!
  have hcent_inv_8 : ∀ t : S, orderOf t = 2 → Nat.card (Subgroup.centralizer ({t} : Set S)) = 8 := by
    intro t ht
    have ht_rem : t ∈ A_rem := by
      simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => by rw [h, orderOf_one] at ht; omega, by rw [ht]; decide, by omega⟩
    have hge8 := hcent_rem_ge8 t ht_rem
    let C := Subgroup.centralizer ({t} : Set S)
    let _ : Fintype C := Fintype.ofFinite C
    have hnot3 : ¬ 3 ∣ Nat.card C := by
      intro h3
      have h3' : 3 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card]; exact h3
      obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card 3 h3'
      have hx_ord : orderOf x₀.1 = 3 := (orderOf_injective C.subtype Subtype.val_injective x₀).trans hx₀
      have hcomm : Commute t x₀.1 := Subgroup.mem_centralizer_iff.mp x₀.2 t (Set.mem_singleton t)
      have hcop : Nat.Coprime (orderOf t) (orderOf x₀.1) := by rw [ht, hx_ord]; decide
      exact hno_ord6 (t * x₀.1) (by rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ht, hx_ord])
    have hnot7 : ¬ 7 ∣ Nat.card C := by
      intro h7
      have h7' : 7 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card]; exact h7
      obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card 7 h7'
      have hx_ord : orderOf x₀.1 = 7 := (orderOf_injective C.subtype Subtype.val_injective x₀).trans hx₀
      obtain ⟨R, hR_le⟩ := (IsPGroup.of_card (n := 1) (p := 7) (G := Subgroup.zpowers x₀.1) (by rw [pow_one, Nat.card_zpowers, hx_ord])).exists_le_sylow
      have hR_eq : Subgroup.zpowers x₀.1 = R.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hR_le (by rw [Nat.card_zpowers, hx_ord, hP7_card R])
      have ht_in_CR : t ∈ Subgroup.centralizer (R : Set S) := by
        rw [Subgroup.mem_centralizer_iff]; intro y hy
        have hy : y ∈ Subgroup.zpowers x₀.1 := hR_eq.symm ▸ (show y ∈ R.toSubgroup from hy)
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have hcomm : t * x₀.1 = x₀.1 * t := Subgroup.mem_centralizer_iff.mp x₀.2 t (Set.mem_singleton t)
        exact (Commute.zpow_left hcomm.symm m).eq
      rw [hC7_eq R] at ht_in_CR
      have h2_dvd7 : 2 ∣ 7 :=
        (by rw [Nat.card_zpowers, ht] : Nat.card (Subgroup.zpowers t) = 2) ▸ hP7_card R ▸ Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr ht_in_CR)
      exact absurd h2_dvd7 (by decide)
    have hdvd504 : Nat.card C ∣ 504 := hcard ▸ C.card_subgroup_dvd_card
    have hle63 : Nat.card C ≤ 63 := proper_card_le_63 hnc hcard C (fun htop => by
      rw [htop, Subgroup.card_top, hcard] at hnot7; exact hnot7 (by decide))
    set c := Nat.card C; interval_cases c <;> omega
  -- Since an involution `t₀` has conjugacy class of size `504 / 8 = 63` inside `A_rem` (`|A_rem| ≤ 63`),
  -- EVERY element of `A_rem` is an involution! Hence every `P : Sylow 2 S` is elementary abelian!
  have h2_S : 2 ∣ Fintype.card S := by rw [← Nat.card_eq_fintype_card, hcard]; decide
  obtain ⟨t₀_inv, ht₀_inv⟩ := exists_prime_orderOf_dvd_card 2 h2_S
  have hall_rem_inv : ∀ g ∈ A_rem, orderOf g = 2 := by
    let C := Subgroup.centralizer ({t₀_inv} : Set S)
    have hC8 : Nat.card C = 8 := hcent_inv_8 t₀_inv ht₀_inv
    have hC_idx : C.index = 63 := by have hm := C.index_mul_card; rw [hC8, hcard] at hm; omega
    let f : S ⧸ C → A_rem := Quotient.lift (fun a : S => ⟨a * t₀_inv * a⁻¹, by
      have ho : orderOf (a * t₀_inv * a⁻¹) = 2 := by
        rw [show a * t₀_inv * a⁻¹ = (MulAut.conj a) t₀_inv from rfl, MulEquiv.orderOf_eq, ht₀_inv]
      simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [h, orderOf_one] at ho; omega, by rw [ho]; decide, by omega⟩⟩)
      (fun a b hab => by
        apply Subtype.ext
        have hmem : a⁻¹ * b ∈ C := QuotientGroup.leftRel_apply.mp hab
        have hcomm : t₀_inv * (a⁻¹ * b) = (a⁻¹ * b) * t₀_inv := Subgroup.mem_centralizer_iff.mp hmem t₀_inv (Set.mem_singleton t₀_inv)
        calc a * t₀_inv * a⁻¹ = a * (a⁻¹ * b * t₀_inv * (a⁻¹ * b)⁻¹) * a⁻¹ := by rw [← hcomm]; group
          _ = b * t₀_inv * b⁻¹ := by group)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq : a * t₀_inv * a⁻¹ = b * t₀_inv * b⁻¹ := congrArg Subtype.val hq
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_centralizer_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
      calc t₀_inv * (a⁻¹ * b) = a⁻¹ * (a * t₀_inv * a⁻¹) * b := by group
        _ = a⁻¹ * (b * t₀_inv * b⁻¹) * b := by rw [heq]
        _ = (a⁻¹ * b) * t₀_inv := by group
    have hArem_eq63 : A_rem.card = 63 := by
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC_idx, Fintype.card_coe] at hle
      omega
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC_idx, Fintype.card_coe, hArem_eq63]⟩ |>.2
    intro g hg
    obtain ⟨q, hq⟩ := hf_surj ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have heq : a * t₀_inv * a⁻¹ = g := congrArg Subtype.val hq
    rw [← heq, show a * t₀_inv * a⁻¹ = (MulAut.conj a) t₀_inv from rfl, MulEquiv.orderOf_eq, ht₀_inv]
  have hP2_elem : ∀ (P : Sylow 2 S) (g : S), g ∈ P.toSubgroup → g * g = 1 := by
    intro P g hg
    by_cases hg1 : g = 1
    · subst hg1; simp
    · have hg_rem : g ∈ A_rem := by
        simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and]
        have hd : orderOf g ∣ 8 := by
          have h := orderOf_dvd_card (x := (⟨g, hg⟩ : P.toSubgroup))
          rw [← Nat.card_eq_fintype_card, hP2_card P] at h
          rwa [← orderOf_injective P.toSubgroup.subtype Subtype.val_injective ⟨g, hg⟩] at h
        have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos g
        set o := orderOf g; refine ⟨hg1, ?_, ?_⟩ <;> (interval_cases o <;> omega)
      have ho2 : orderOf g = 2 := hall_rem_inv g hg_rem
      have h2 : g ^ 2 = 1 := ho2 ▸ pow_orderOf_eq_one g
      simpa [sq] using h2
  have hP2_comm : ∀ P : Sylow 2 S, IsMulCommutative P.toSubgroup := fun P =>
    ⟨⟨fun a b => Subtype.ext (by
      have ha := hP2_elem P a.1 a.2
      have hb := hP2_elem P b.1 b.2
      have hab := hP2_elem P (a.1 * b.1) (P.toSubgroup.mul_mem a.2 b.2)
      calc a.1 * b.1 = a.1 * b.1 * (a.1 * b.1 * (a.1 * b.1)) := by rw [hab, mul_one]
        _ = (a.1 * b.1 * a.1 * b.1) * a.1 * b.1 := by group
        _ = b.1 * a.1 := by
          have h1 : a.1 * b.1 * a.1 * b.1 = 1 := by simpa [mul_assoc] using hab
          have h2 : a.1⁻¹ = a.1 := inv_eq_of_mul_eq_one_right ha
          have h3 : b.1⁻¹ = b.1 := inv_eq_of_mul_eq_one_right hb
          calc (a.1 * b.1 * a.1 * b.1) * a.1 * b.1 = 1 * a.1 * b.1 := by rw [h1]
            _ = a.1 * b.1 := by group
            _ = (a.1 * b.1)⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
            _ = b.1⁻¹ * a.1⁻¹ := mul_inv_rev a.1 b.1
            _ = b.1 * a.1 := by rw [h2, h3])⟩⟩
  -- 7) Force `n_2 = 9` and `|N(P2)| = 56`!
  have hn2_eq9 : Nat.card (Sylow 2 S) = 9 := by
    let P₀ : Sylow 2 S := Classical.arbitrary _
    have hP₀_idx : P₀.toSubgroup.index = 63 := by
      have hm := P₀.toSubgroup.index_mul_card
      change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
      rw [hP2_card P₀, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 2 S) ∣ 63 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hge2 := two_le_card_sylow hnc (by decide : Nat.Prime 2) (by rw [hcard]; decide)
    have hN_ne : Subgroup.normalizer (P₀ : Set S) ≠ ⊤ := by
      intro htop
      have h1 : (Subgroup.normalizer (P₀ : Set S)).index = 1 := by rw [htop, Subgroup.index_top]
      rw [Sylow.card_eq_index_normalizer P₀] at hge2; omega
    have hge8 : 8 ≤ Nat.card (Sylow 2 S) := by
      rw [Sylow.card_eq_index_normalizer P₀]; exact proper_index_ge_eight hnc hcard _ hN_ne
    have hle63 : Nat.card (Sylow 2 S) ≤ 63 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 2 S) = 9 ∨ Nat.card (Sylow 2 S) = 21 ∨ Nat.card (Sylow 2 S) = 63 := by
      set c := Nat.card (Sylow 2 S); interval_cases c <;> omega
    rcases hcases with h9 | h21 | h63
    · exact h9
    · -- Rule out `n_2 = 21`: `|N(P₀)| = 24`, so `∃ x ∈ N(P₀)` of order 3; `x` acts on `P₀ \ {1}` (size 7, `7 % 3 = 1`),
      -- so `x` fixes some `t ∈ P₀ \ {1}` (involution!), giving `t * x` of order 6!
      exfalso
      let N2 := Subgroup.normalizer (P₀ : Set S)
      have hN2_card : Nat.card N2 = 24 := by
        have hm := N2.index_mul_card
        rw [(Sylow.card_eq_index_normalizer P₀).symm.trans h21, hcard] at hm; omega
      let _ : Fintype N2 := Fintype.ofFinite N2
      have h3_N2 : 3 ∣ Fintype.card N2 := by rw [← Nat.card_eq_fintype_card, hN2_card]; decide
      obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card 3 h3_N2
      have hx_ord : orderOf x₀.1 = 3 := (orderOf_injective N2.subtype Subtype.val_injective x₀).trans hx₀
      -- Action of `⟨x₀⟩` (order 3) on `P₀` (order 8) has fixed points ≡ 8 ≡ 2 (mod 3), so ≥ 2 fixed points -> some `t ≠ 1`!
      let X : Subgroup N2 := Subgroup.zpowers x₀
      have hX_pg : IsPGroup 3 X := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hx₀])
      let : MulAction X P₀.toSubgroup :=
        { smul := fun g u => ⟨g.1.1 * u.1 * g.1.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.1.2 u.1).mp u.2⟩
          one_smul := fun u => Subtype.ext (by change (1 : S) * u.1 * (1 : S)⁻¹ = u.1; group)
          mul_smul := fun g₁ g₂ u => Subtype.ext (by change (g₁.1.1 * g₂.1.1) * u.1 * (g₁.1.1 * g₂.1.1)⁻¹ = g₁.1.1 * (g₂.1.1 * u.1 * g₂.1.1⁻¹) * g₁.1.1⁻¹; group) }
      have hmod3 : Nat.card P₀.toSubgroup ≡ Nat.card (MulAction.fixedPoints X P₀.toSubgroup) [MOD 3] :=
        hX_pg.card_modEq_card_fixedPoints P₀.toSubgroup
      rw [show Nat.card P₀.toSubgroup = 8 from hP2_card P₀] at hmod3
      have hfix_ge2 : 2 ≤ Nat.card (MulAction.fixedPoints X P₀.toSubgroup) := by
        have hm : 8 % 3 = Nat.card (MulAction.fixedPoints X P₀.toSubgroup) % 3 := hmod3
        omega
      have hnt : Nontrivial (MulAction.fixedPoints X P₀.toSubgroup) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have h1_fix : (⟨1, P₀.toSubgroup.one_mem⟩ : P₀.toSubgroup) ∈ MulAction.fixedPoints X P₀.toSubgroup :=
        fun g => Subtype.ext (by change g.1.1 * 1 * g.1.1⁻¹ = 1; group)
      obtain ⟨⟨t, ht_fix⟩, ht_ne1⟩ := exists_ne (⟨⟨1, P₀.toSubgroup.one_mem⟩, h1_fix⟩ : MulAction.fixedPoints X P₀.toSubgroup)
      have ht_val_ne1 : t.1 ≠ 1 := fun h => ht_ne1 (Subtype.ext (Subtype.ext h))
      have hxt : x₀.1 * t.1 * x₀.1⁻¹ = t.1 := congrArg Subtype.val (ht_fix ⟨x₀, Subgroup.mem_zpowers x₀⟩)
      have hcomm : Commute t.1 x₀.1 := by
        calc t.1 * x₀.1 = (x₀.1 * t.1 * x₀.1⁻¹) * x₀.1 := by rw [hxt]
          _ = x₀.1 * t.1 := by group
      have ht_ord2 : orderOf t.1 = 2 := by
        have hsq : t.1 ^ 2 = 1 := by rw [sq]; exact hP2_elem P₀ t.1 t.2
        have hd : orderOf t.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
        have hne1 : orderOf t.1 ≠ 1 := fun h => ht_val_ne1 (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos t.1
        set o := orderOf t.1; interval_cases o <;> omega
      have hcop : Nat.Coprime (orderOf t.1) (orderOf x₀.1) := by rw [ht_ord2, hx_ord]; decide
      exact hno_ord6 (t.1 * x₀.1) (by rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ht_ord2, hx_ord])
    · -- Rule out `n_2 = 63`: `|N(P₀)| = 8 = |P₀|`, so `N(P₀) = P₀ ≤ C(P₀)` -> `false_of_normalizer_le_centralizer`!
      exfalso
      let N2 := Subgroup.normalizer (P₀ : Set S)
      have hN2_card : Nat.card N2 = 8 := by
        have hm := N2.index_mul_card
        rw [(Sylow.card_eq_index_normalizer P₀).symm.trans h63, hcard] at hm; omega
      have hN2_eq_P0 : N2 = P₀.toSubgroup :=
        (subgroup_eq_of_le_of_card_eq P₀.le_normalizer ((hP2_card P₀).trans hN2_card.symm)).symm
      have hP0_le_C : P₀.toSubgroup ≤ Subgroup.centralizer (P₀ : Set S) := fun g hg =>
        Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val ((hP2_comm P₀).is_comm.comm ⟨x, hx⟩ ⟨g, hg⟩)
      exact false_of_normalizer_le_centralizer hnc (by decide : Nat.Prime 2) P₀
        (by rw [hP2_card P₀]; decide) (by change N2 ≤ Subgroup.centralizer (P₀ : Set S); rw [hN2_eq_P0]; exact hP0_le_C)
  -- 8) Now `n_2 = 9`, `|N(P)| = 56`, distinct Sylow 2-subgroups intersect trivially, and `S` acts faithfully on `Sylow 2 S`!
  have hN2_card : ∀ P : Sylow 2 S, Nat.card (Subgroup.normalizer (P : Set S)) = 56 := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hm := N.index_mul_card
    rw [(Sylow.card_eq_index_normalizer P).symm.trans hn2_eq9, hcard] at hm; change Nat.card N = 56; omega
  have hP2_disj : ∀ P Q : Sylow 2 S, P ≠ Q → (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = ⊥ := by
    intro P Q hPQ
    by_contra hne_bot
    obtain ⟨g, ⟨hgP, hgQ⟩, hg1⟩ : ∃ g ∈ (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S), g ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne_bot (Subgroup.ext fun x => ⟨fun hx => hall x hx, fun hx => by rw [Subgroup.mem_bot.mp hx]; exact Subgroup.one_mem _⟩)
    have hg_ord2 : orderOf g = 2 := by
      have hsq : g ^ 2 = 1 := by rw [sq]; exact hP2_elem P g hgP
      have hd := orderOf_dvd_of_pow_eq_one hsq
      have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
      have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos g
      set o := orderOf g; interval_cases o <;> omega
    have hCg8 := hcent_inv_8 g hg_ord2
    have hP_le : P.toSubgroup ≤ Subgroup.centralizer ({g} : Set S) := fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun _ h => by
        rw [Set.mem_singleton_iff.mp h]
        exact congrArg Subtype.val ((hP2_comm P).is_comm.comm ⟨g, hgP⟩ ⟨x, hx⟩)
    have hQ_le : Q.toSubgroup ≤ Subgroup.centralizer ({g} : Set S) := fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun _ h => by
        rw [Set.mem_singleton_iff.mp h]
        exact congrArg Subtype.val ((hP2_comm Q).is_comm.comm ⟨g, hgQ⟩ ⟨x, hx⟩)
    have hP_eq := subgroup_eq_of_le_of_card_eq hP_le ((hP2_card P).trans hCg8.symm)
    have hQ_eq := subgroup_eq_of_le_of_card_eq hQ_le ((hP2_card Q).trans hCg8.symm)
    exact hPQ (Sylow.ext (hP_eq.trans hQ_eq.symm))
  -- Pick `P₀ ≠ P₁ : Sylow 2 S`. `P₀` acts freely and transitively on `Sylow 2 S \ {P₀}`!
  have hnt2 : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hn2_eq9]; decide)
  let P₀ : Sylow 2 S := Classical.arbitrary _
  obtain ⟨P₁, hP10_ne⟩ := exists_ne P₀
  have hP0_free : ∀ g ∈ P₀.toSubgroup, g ≠ 1 → ∀ Q : Sylow 2 S, g • Q = Q → Q = P₀ := by
    intro g hg hg1 Q hgQ
    -- `g ∈ N(Q)` (`|N(Q)| = 56`), and `Q` is the UNIQUE Sylow 2-subgroup of `N(Q)` -> `g ∈ Q` -> `Q = P₀`!
    have hg_in_NQ : g ∈ Subgroup.normalizer (Q : Set S) := Sylow.smul_eq_iff_mem_normalizer.mp hgQ
    have hg_in_Q : g ∈ Q.toSubgroup := by
      let NQ := Subgroup.normalizer (Q : Set S)
      have hNQ56 := hN2_card Q
      let _ : Finite (Sylow 2 NQ) := finite_sylow NQ 2
      have hQ_sub_card : Nat.card (Q.toSubgroup.subgroupOf NQ) = 8 :=
        (Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, Q.le_normalizer z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP2_card Q)
      have hQ_sub_pg : IsPGroup 2 (Q.toSubgroup.subgroupOf NQ) :=
        IsPGroup.of_card (n := 3) (by rw [show 2 ^ 3 = 8 by decide]; exact hQ_sub_card)
      obtain ⟨T_Q, hTQ⟩ := hQ_sub_pg.exists_le_sylow
      have hTQ_card : Nat.card T_Q = 8 := sylow_card_of_eq_pow_mul 2 3 7 (by decide) (by decide) (by decide) hNQ56 T_Q
      have hTQ_eq : Q.toSubgroup.subgroupOf NQ = T_Q.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hTQ (hQ_sub_card.trans hTQ_card.symm)
      have hTQ_norm : T_Q.toSubgroup.Normal := ⟨fun x hx a => by
        rw [← hTQ_eq] at hx ⊢
        exact (Subgroup.mem_normalizer_iff.mp a.2 x.1).mp hx⟩
      have hg_sq : (⟨g, hg_in_NQ⟩ : NQ) ^ 2 = 1 := Subtype.ext (by rw [sq]; exact hP2_elem P₀ g hg)
      have hg_pg : IsPGroup 2 (Subgroup.zpowers (⟨g, hg_in_NQ⟩ : NQ)) :=
        IsPGroup.of_card (n := 1) (by
          rw [pow_one, Nat.card_zpowers]
          have hd := orderOf_dvd_of_pow_eq_one hg_sq
          have hne1 : orderOf (⟨g, hg_in_NQ⟩ : NQ) ≠ 1 := fun h => hg1 (congrArg Subtype.val (orderOf_eq_one_iff.mp h))
          have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos (⟨g, hg_in_NQ⟩ : NQ)
          set o := orderOf (⟨g, hg_in_NQ⟩ : NQ); interval_cases o <;> omega)
      obtain ⟨T_g, hTg⟩ := hg_pg.exists_le_sylow
      -- Since `T_Q` is normal in `NQ`, `T_g = T_Q`!
      have hTg_eq : T_g = T_Q := by
        obtain ⟨a, ha⟩ := MulAction.exists_smul_eq NQ T_Q T_g
        have h : a • T_Q = T_Q := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.normalizer_eq_top_iff.mpr hTQ_norm ▸ Subgroup.mem_top a)
        exact ha.symm.trans h
      have hmem : (⟨g, hg_in_NQ⟩ : NQ) ∈ Q.toSubgroup.subgroupOf NQ := by
        rw [hTQ_eq]; exact hTg_eq ▸ hTg (Subgroup.mem_zpowers _)
      exact hmem
    by_contra hne
    have hmem : g ∈ (P₀.toSubgroup ⊓ Q.toSubgroup : Subgroup S) := ⟨hg, hg_in_Q⟩
    rw [hP2_disj P₀ Q (Ne.symm hne)] at hmem; exact hg1 hmem
  -- Stabilizer `H = N(P₀) ∩ N(P₁)` has order `7`: `H = ⟨y₀⟩`!
  let N0 := Subgroup.normalizer (P₀ : Set S)
  let H : Subgroup S := N0 ⊓ Subgroup.normalizer (P₁ : Set S)
  have hH_card7 : Nat.card H = 7 := by
    -- `P₀` acts transitively on `Sylow 2 S \ {P₀}` (size 8), so `N0` acts transitively on `Sylow 2 S \ {P₀}`,
    -- with stabilizer `H.subgroupOf N0` of index `8`, hence `|H| = 56 / 8 = 7`!
    let orb (g : P₀.toSubgroup) : {Q : Sylow 2 S // Q ≠ P₀} :=
      ⟨g.1 • P₁, fun heq => hP10_ne (by
        have h1 : g.1⁻¹ • (g.1 • P₁) = g.1⁻¹ • P₀ := congrArg (g.1⁻¹ • ·) heq
        rw [inv_smul_smul] at h1
        exact h1.trans (Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem g.2))))⟩
    have horb_inj : Function.Injective orb := by
      intro a b hab
      have h1 : (b.1⁻¹ * a.1) • P₁ = P₁ := by
        have hab' : a.1 • P₁ = b.1 • P₁ := congrArg Subtype.val hab
        rw [mul_smul, hab', inv_smul_smul]
      by_contra hne
      have hba : b.1⁻¹ * a.1 ≠ 1 := fun h => hne (Subtype.ext (inv_mul_eq_one.mp h).symm)
      exact hP10_ne (hP0_free _ (P₀.toSubgroup.mul_mem (P₀.toSubgroup.inv_mem b.2) a.2) hba P₁ h1)
    have hcod8 : Fintype.card {Q : Sylow 2 S // Q ≠ P₀} = 8 := by
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun Q : Sylow 2 S => Q = P₀))
      have h1 : Fintype.card {Q : Sylow 2 S // Q = P₀} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨P₀, rfl⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
      have h9' : Fintype.card (Sylow 2 S) = 9 := by rw [← Nat.card_eq_fintype_card]; exact hn2_eq9
      rw [Fintype.card_sum, h1, h9'] at hsum
      change 1 + Fintype.card {Q : Sylow 2 S // Q ≠ P₀} = 9 at hsum; omega
    have horb_surj : Function.Surjective orb :=
      (Fintype.bijective_iff_injective_and_card orb).mpr ⟨horb_inj, by rw [← Nat.card_eq_fintype_card, hP2_card P₀, hcod8]⟩ |>.2
    let H_N0 : Subgroup N0 := H.subgroupOf N0
    let f : N0 ⧸ H_N0 → {Q : Sylow 2 S // Q ≠ P₀} := Quotient.lift (fun a : N0 => ⟨a.1 • P₁, fun heq => hP10_ne (by
      have h1 : a.1⁻¹ • (a.1 • P₁) = a.1⁻¹ • P₀ := congrArg (a.1⁻¹ • ·) heq
      rw [inv_smul_smul] at h1
      exact h1.trans (Sylow.smul_eq_iff_mem_normalizer.mpr (N0.inv_mem a.2)))⟩)
      (fun a b hab => by
        apply Subtype.ext
        have hmem : (a⁻¹ * b).1 ∈ Subgroup.normalizer (P₁ : Set S) := (QuotientGroup.leftRel_apply.mp hab).2
        have hfix : (a.1⁻¹ * b.1) • P₁ = P₁ := Sylow.smul_eq_iff_mem_normalizer.mpr hmem
        calc a.1 • P₁ = a.1 • ((a.1⁻¹ * b.1) • P₁) := by rw [hfix]
          _ = b.1 • P₁ := by rw [← mul_smul]; simp)
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro q₁ q₂ hq
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
        have heq : a.1 • P₁ = b.1 • P₁ := congrArg Subtype.val hq
        apply QuotientGroup.eq.mpr
        refine ⟨(a⁻¹ * b).2, Sylow.smul_eq_iff_mem_normalizer.mp ?_⟩
        change (a.1⁻¹ * b.1) • P₁ = P₁
        rw [mul_smul, ← heq, inv_smul_smul]
      · intro Q
        obtain ⟨g, hg⟩ := horb_surj Q
        exact ⟨QuotientGroup.mk ⟨g.1, P₀.le_normalizer g.2⟩, hg⟩
    have hidx8 : H_N0.index = 8 := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.ofBijective f hf_bij), hcod8]
    have hm := H_N0.index_mul_card
    rw [hidx8, hN2_card P₀] at hm
    have hH_eq : Nat.card H = Nat.card H_N0 :=
      Nat.card_congr { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2⟩, invFun := fun z => ⟨z.1.1, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    omega
  -- Pick `y₀ ∈ H` of order `7` and `u ∈ P₀ \ {1}` (order `2`).
  let _ : Fintype H := Fintype.ofFinite H
  have h7_H : 7 ∣ Fintype.card H := by rw [← Nat.card_eq_fintype_card, hH_card7]
  obtain ⟨y₀_sub, hy₀_ord_sub⟩ := exists_prime_orderOf_dvd_card 7 h7_H
  let y₀ : S := y₀_sub.1
  have hy₀_ord : orderOf y₀ = 7 := (orderOf_injective H.subtype Subtype.val_injective y₀_sub).trans hy₀_ord_sub
  have hy₀_N0 : y₀ ∈ N0 := y₀_sub.2.1
  have hy₀_N1 : y₀ ∈ Subgroup.normalizer (P₁ : Set S) := y₀_sub.2.2
  have hP0_nt : Nontrivial P₀.toSubgroup := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP2_card P₀]; decide)
  obtain ⟨u_sub, hu_ne1_sub⟩ := exists_ne (1 : P₀.toSubgroup)
  let u : S := u_sub.1
  have hu_P0 : u ∈ P₀.toSubgroup := u_sub.2
  have hu_ne1 : u ≠ 1 := fun h => hu_ne1_sub (Subtype.ext h)
  -- Conjugation by `y₀` acts freely on `P₀ \ {1}` (since `|C(x)| = 8` for any `x ∈ P₀ \ {1}`, so `y₀ ∉ C(x)`!).
  -- Find `y ∈ {y₀, y₀⁻¹}` such that `u * (y * u * y⁻¹) = y ^ 3 * u * y ^ (-3 : ℤ)`!
  have hy_exists : ∃ y : S, orderOf y = 7 ∧ y ∈ N0 ∧ y ∈ Subgroup.normalizer (P₁ : Set S) ∧
      u * (y * u * y⁻¹) = y ^ 3 * u * (y ^ 3)⁻¹ := by
    let cj (k : ℕ) : S := y₀ ^ k * u * (y₀ ^ k)⁻¹
    have hcj_P0 : ∀ k : ℕ, cj k ∈ P₀.toSubgroup := fun k =>
      (Subgroup.mem_normalizer_iff.mp (N0.pow_mem hy₀_N0 k) u).mp hu_P0
    have hcj_ne1 : ∀ k : ℕ, cj k ≠ 1 := fun k h => hu_ne1 (by
      calc u = (y₀ ^ k)⁻¹ * cj k * y₀ ^ k := by dsimp only [cj]; group
        _ = (y₀ ^ k)⁻¹ * 1 * y₀ ^ k := by rw [h]
        _ = 1 := by group)
    have hcj_inj : Function.Injective (fun k : Fin 7 => cj k.val) := by
      intro i j hij
      by_contra hne
      have hcomm : y₀ ^ (j.val : ℤ) * u * (y₀ ^ (j.val : ℤ))⁻¹ = y₀ ^ (i.val : ℤ) * u * (y₀ ^ (i.val : ℤ))⁻¹ := by
        simpa [cj] using hij.symm
      have hd_comm : (y₀ ^ ((i.val : ℤ) - j.val)) * u = u * (y₀ ^ ((i.val : ℤ) - j.val)) := by
        calc y₀ ^ ((i.val : ℤ) - j.val) * u
            = (y₀ ^ (j.val : ℤ))⁻¹ * (y₀ ^ (i.val : ℤ) * u * (y₀ ^ (i.val : ℤ))⁻¹) * y₀ ^ (i.val : ℤ) := by
              rw [zpow_sub]; group
          _ = (y₀ ^ (j.val : ℤ))⁻¹ * (y₀ ^ (j.val : ℤ) * u * (y₀ ^ (j.val : ℤ))⁻¹) * y₀ ^ (i.val : ℤ) := by rw [hcomm]
          _ = u * y₀ ^ ((i.val : ℤ) - j.val) := by rw [zpow_sub]; group
      have hd_ne1 : y₀ ^ ((i.val : ℤ) - j.val) ≠ 1 := by
        intro h1
        have hdvd : (7 : ℤ) ∣ (i.val : ℤ) - j.val := by
          have h := orderOf_dvd_iff_zpow_eq_one.mpr h1; rw [hy₀_ord] at h; exact h
        have hi := i.isLt; have hj := j.isLt
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        exact hne (Fin.ext (by omega))
      have hd_ord7 : orderOf (y₀ ^ ((i.val : ℤ) - j.val)) = 7 := by
        have h7 : (y₀ ^ ((i.val : ℤ) - j.val)) ^ 7 = 1 := by
          have hy07 : y₀ ^ 7 = 1 := hy₀_ord ▸ pow_orderOf_eq_one y₀
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy07, one_zpow]
        have hd := orderOf_dvd_of_pow_eq_one h7
        have hne1 : orderOf (y₀ ^ ((i.val : ℤ) - j.val)) ≠ 1 := fun h => hd_ne1 (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos (y₀ ^ ((i.val : ℤ) - j.val))
        set o := orderOf (y₀ ^ ((i.val : ℤ) - j.val)); interval_cases o <;> omega
      have hu_ord2 : orderOf u = 2 := by
        have hsq : u ^ 2 = 1 := by rw [sq]; exact hP2_elem P₀ u hu_P0
        have hd := orderOf_dvd_of_pow_eq_one hsq
        have hne1 : orderOf u ≠ 1 := fun h => hu_ne1 (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos u
        set o := orderOf u; interval_cases o <;> omega
      have h7_dvd8 : 7 ∣ 8 := by
        rw [← hcent_inv_8 u hu_ord2]
        have hle : Subgroup.zpowers (y₀ ^ ((i.val : ℤ) - j.val)) ≤ Subgroup.centralizer ({u} : Set S) :=
          Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact hd_comm.symm)
        exact (by rw [Nat.card_zpowers, hd_ord7] : Nat.card (Subgroup.zpowers (y₀ ^ ((i.val : ℤ) - j.val))) = 7) ▸ Subgroup.card_dvd_of_le hle
      exact absurd h7_dvd8 (by decide)
    -- `cj` surjects onto `P₀ \ {1}` (card 7)!
    let f7 : Fin 7 → {x : P₀.toSubgroup // x.1 ≠ 1} := fun k => ⟨⟨cj k.val, hcj_P0 k.val⟩, hcj_ne1 k.val⟩
    have hf7_inj : Function.Injective f7 := fun i j h => hcj_inj (congrArg (fun z => z.1.1) h)
    have hcod7 : Fintype.card {x : P₀.toSubgroup // x.1 ≠ 1} = 7 := by
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : P₀.toSubgroup => x.1 = 1))
      have h1 : Fintype.card {x : P₀.toSubgroup // x.1 = 1} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, P₀.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
      have hP0' : Fintype.card P₀.toSubgroup = 8 := by rw [← Nat.card_eq_fintype_card]; exact hP2_card P₀
      rw [Fintype.card_sum, h1, hP0'] at hsum
      change 1 + Fintype.card {x : P₀.toSubgroup // x.1 ≠ 1} = 8 at hsum; omega
    have hf7_surj : Function.Surjective f7 :=
      (Fintype.bijective_iff_injective_and_card f7).mpr ⟨hf7_inj, by rw [Fintype.card_fin, hcod7]⟩ |>.2
    have hu01_ne1 : cj 0 * cj 1 ≠ 1 := by
      intro h1
      have h01 : cj 0 = cj 1 := by
        have hsq := hP2_elem P₀ (cj 0) (hcj_P0 0)
        calc cj 0 = cj 0 * (cj 0 * cj 1) := by rw [h1, mul_one]
          _ = (cj 0 * cj 0) * cj 1 := by group
          _ = cj 1 := by rw [hsq, one_mul]
      exact absurd (hcj_inj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) h01) (by decide)
    obtain ⟨k, hk⟩ := hf7_surj ⟨⟨cj 0 * cj 1, P₀.toSubgroup.mul_mem (hcj_P0 0) (hcj_P0 1)⟩, hu01_ne1⟩
    have hk_eq : cj k.val = cj 0 * cj 1 := congrArg (fun z => z.1.1) hk
    have hcj_mod : ∀ n : ℕ, cj (n % 7) = cj n := fun n => by
      dsimp only [cj]
      have h1 : y₀ ^ (n % 7) = y₀ ^ n := by rw [← hy₀_ord, pow_mod_orderOf]
      rw [h1]
    have hcj_shift : ∀ r : ℕ, cj ((k.val + r) % 7) = cj (r % 7) * cj ((1 + r) % 7) := fun r => by
      rw [hcj_mod, hcj_mod, hcj_mod]
      have hstep : y₀ ^ r * (cj k.val) * (y₀ ^ r)⁻¹ = y₀ ^ r * (cj 0 * cj 1) * (y₀ ^ r)⁻¹ := by rw [hk_eq]
      have hl : y₀ ^ r * cj k.val * (y₀ ^ r)⁻¹ = cj (k.val + r) := by
        dsimp only [cj]; rw [add_comm, pow_add, mul_inv_rev]; group
      have hr : y₀ ^ r * (cj 0 * cj 1) * (y₀ ^ r)⁻¹ = cj r * cj (1 + r) := by
        dsimp only [cj]
        calc y₀ ^ r * (y₀ ^ 0 * u * (y₀ ^ 0)⁻¹ * (y₀ ^ 1 * u * (y₀ ^ 1)⁻¹)) * (y₀ ^ r)⁻¹
            = (y₀ ^ r * u * (y₀ ^ r)⁻¹) * ((y₀ ^ r * y₀) * u * (y₀ ^ r * y₀)⁻¹) := by
              simp only [pow_zero, one_mul, inv_one, mul_one, pow_one, mul_inv_rev]; group
          _ = (y₀ ^ r * u * (y₀ ^ r)⁻¹) * (y₀ ^ (1 + r) * u * (y₀ ^ (1 + r))⁻¹) := by
              rw [add_comm 1 r, pow_succ]
      rw [← hl, ← hr]; exact hstep
    have hcomm_cj : ∀ a b : ℕ, cj a * cj b = cj b * cj a := fun a b =>
      congrArg Subtype.val ((hP2_comm P₀).is_comm.comm ⟨cj a, hcj_P0 a⟩ ⟨cj b, hcj_P0 b⟩)
    have hsq_cj : ∀ a : ℕ, cj a * cj a = 1 := fun a => hP2_elem P₀ (cj a) (hcj_P0 a)
    fin_cases k
    · -- k = 0: cj 0 = cj 0 * cj 1 -> cj 1 = 1
      exfalso; have h1 : cj 1 = 1 := by
        calc cj 1 = cj 0 * (cj 0 * cj 1) := by rw [← mul_assoc, hsq_cj 0, one_mul]
          _ = cj 0 * cj 0 := by rw [← hk_eq]
          _ = 1 := hsq_cj 0
      exact hcj_ne1 1 h1
    · -- k = 1: cj 1 = cj 0 * cj 1 -> cj 0 = 1
      exfalso; have h0 : cj 0 = 1 := by
        calc cj 0 = (cj 0 * cj 1) * cj 1 := by rw [mul_assoc, hsq_cj 1, mul_one]
          _ = cj 1 * cj 1 := by rw [← hk_eq]
          _ = 1 := hsq_cj 1
      exact hcj_ne1 0 h0
    · -- k = 2: cj 2 = cj 0 * cj 1, shift by 1 -> cj 3 = cj 1 * cj 2 = cj 0!
      exfalso
      have h3 : cj 3 = cj 0 := by
        have hs := hcj_shift 1; simp only [Nat.reduceAdd, Nat.reduceMod] at hs
        rw [hs, hk_eq]
        calc cj 1 * (cj 0 * cj 1) = (cj 1 * cj 1) * cj 0 := by rw [hcomm_cj 0 1, ← mul_assoc]
          _ = cj 0 := by rw [hsq_cj 1, one_mul]
      exact absurd (hcj_inj (a₁ := ⟨3, by decide⟩) (a₂ := ⟨0, by decide⟩) h3) (by decide)
    · -- k = 3: EXACT MATCH with `y = y₀`!
      refine ⟨y₀, hy₀_ord, hy₀_N0, hy₀_N1, ?_⟩
      simpa [cj] using hk_eq.symm
    · -- k = 4: cj 4 = cj 0 * cj 1, shift by 3 -> cj 0 = cj 3 * cj 4 -> cj 3 = cj 1!
      exfalso
      have h31 : cj 3 = cj 1 := by
        have hs := hcj_shift 3; simp only [Nat.reduceAdd, Nat.reduceMod] at hs
        calc cj 3 = (cj 3 * cj 4) * cj 4 := by rw [mul_assoc, hsq_cj 4, mul_one]
          _ = cj 0 * (cj 0 * cj 1) := by rw [← hs, hk_eq]
          _ = cj 1 := by rw [← mul_assoc, hsq_cj 0, one_mul]
      exact absurd (hcj_inj (a₁ := ⟨3, by decide⟩) (a₂ := ⟨1, by decide⟩) h31) (by decide)
    · -- k = 5: EXACT MATCH with `y = y₀⁻¹`!
      refine ⟨y₀⁻¹, by rw [orderOf_inv, hy₀_ord], N0.inv_mem hy₀_N0, (Subgroup.normalizer (P₁ : Set S)).inv_mem hy₀_N1, ?_⟩
      have hs := hcj_shift 6; simp only [Nat.reduceAdd, Nat.reduceMod] at hs
      -- `hs : cj 4 = cj 6 * cj 0`! And `y₀⁻¹ = y₀ ^ 6`, `(y₀⁻¹)^3 = y₀ ^ 4`!
      have hy7 : y₀ ^ 7 = 1 := hy₀_ord ▸ pow_orderOf_eq_one y₀
      have hinv1 : y₀⁻¹ = y₀ ^ 6 := eq_inv_of_mul_eq_one_right (by rw [← pow_succ', hy7]) |>.symm
      have hinv3 : (y₀⁻¹) ^ 3 = y₀ ^ 4 := by
        rw [hinv1, ← pow_mul]
        calc y₀ ^ (6 * 3) = y₀ ^ 4 * (y₀ ^ 7) ^ 2 := by rw [← pow_mul, ← pow_add]
          _ = y₀ ^ 4 := by rw [hy7, one_pow, mul_one]
      rw [hinv3, hinv1]
      calc u * (y₀ ^ 6 * u * (y₀ ^ 6)⁻¹) = cj 0 * cj 6 := by simp [cj]
        _ = cj 6 * cj 0 := hcomm_cj 0 6
        _ = cj 4 := hs.symm
    · -- k = 6: cj 6 = cj 0 * cj 1, shift by 1 -> cj 0 = cj 1 * cj 2 -> cj 2 = cj 6!
      exfalso
      have h26 : cj 2 = cj 6 := by
        have hs := hcj_shift 1; simp only [Nat.reduceAdd, Nat.reduceMod] at hs
        calc cj 2 = cj 1 * (cj 1 * cj 2) := by rw [← mul_assoc, hsq_cj 1, one_mul]
          _ = cj 1 * cj 0 := by rw [← hs]
          _ = cj 0 * cj 1 := hcomm_cj 1 0
          _ = cj 6 := hk_eq.symm
      exact absurd (hcj_inj (a₁ := ⟨2, by decide⟩) (a₂ := ⟨6, by decide⟩) h26) (by decide)
  obtain ⟨y, hy_ord, hy_N0, hy_N1, hy_rel⟩ := hy_exists
  -- Define `u_k = y ^ k * u * (y ^ k)⁻¹` for `k = 0..6`, and the labeling `lbl : Fin 9 → Sylow 2 S`!
  let uk (k : ℕ) : S := y ^ k * u * (y ^ k)⁻¹
  have huk_P0 : ∀ k : ℕ, uk k ∈ P₀.toSubgroup := fun k =>
    (Subgroup.mem_normalizer_iff.mp (N0.pow_mem hy_N0 k) u).mp hu_P0
  have huk_ne1 : ∀ k : ℕ, uk k ≠ 1 := fun k h => hu_ne1 (by
    calc u = (y ^ k)⁻¹ * uk k * y ^ k := by dsimp only [uk]; group
      _ = (y ^ k)⁻¹ * 1 * y ^ k := by rw [h]
      _ = 1 := by group)
  have hy7 : y ^ 7 = 1 := hy_ord ▸ pow_orderOf_eq_one y
  have huk_mod : ∀ k : ℕ, uk (k % 7) = uk k := fun k => by
    dsimp only [uk]; rw [show y ^ (k % 7) = y ^ k from by rw [← hy_ord, pow_mod_orderOf]]
  have huk_comm : ∀ a b : ℕ, uk a * uk b = uk b * uk a := fun a b =>
    congrArg Subtype.val ((hP2_comm P₀).is_comm.comm ⟨uk a, huk_P0 a⟩ ⟨uk b, huk_P0 b⟩)
  have huk_sq : ∀ a : ℕ, uk a * uk a = 1 := fun a => hP2_elem P₀ (uk a) (huk_P0 a)
  have huk_shift : ∀ r : ℕ, uk ((3 + r) % 7) = uk (r % 7) * uk ((1 + r) % 7) := fun r => by
    rw [huk_mod, huk_mod, huk_mod]
    have hstep : y ^ r * uk 3 * (y ^ r)⁻¹ = y ^ r * (uk 0 * uk 1) * (y ^ r)⁻¹ := by
      congr 1; simpa [uk] using hy_rel.symm
    have hl : y ^ r * uk 3 * (y ^ r)⁻¹ = uk (3 + r) := by
      dsimp only [uk]; rw [add_comm 3 r, pow_add, mul_inv_rev]; group
    have hr : y ^ r * (uk 0 * uk 1) * (y ^ r)⁻¹ = uk r * uk (1 + r) := by
      dsimp only [uk]
      calc y ^ r * (y ^ 0 * u * (y ^ 0)⁻¹ * (y ^ 1 * u * (y ^ 1)⁻¹)) * (y ^ r)⁻¹
          = (y ^ r * u * (y ^ r)⁻¹) * ((y ^ r * y) * u * (y ^ r * y)⁻¹) := by
            simp only [pow_zero, one_mul, inv_one, mul_one, pow_one, mul_inv_rev]; group
        _ = (y ^ r * u * (y ^ r)⁻¹) * (y ^ (1 + r) * u * (y ^ (1 + r))⁻¹) := by rw [add_comm 1 r, pow_succ]
    rw [← hl, ← hr]; exact hstep
  have huk_inj : Function.Injective (fun k : Fin 7 => uk k.val) := by
    intro i j hij
    by_contra hne
    have hcomm : y ^ (j.val : ℤ) * u * (y ^ (j.val : ℤ))⁻¹ = y ^ (i.val : ℤ) * u * (y ^ (i.val : ℤ))⁻¹ := by
      simpa [uk] using hij.symm
    have hd_comm : (y ^ ((i.val : ℤ) - j.val)) * u = u * (y ^ ((i.val : ℤ) - j.val)) := by
      calc y ^ ((i.val : ℤ) - j.val) * u
          = (y ^ (j.val : ℤ))⁻¹ * (y ^ (i.val : ℤ) * u * (y ^ (i.val : ℤ))⁻¹) * y ^ (i.val : ℤ) := by rw [zpow_sub]; group
        _ = (y ^ (j.val : ℤ))⁻¹ * (y ^ (j.val : ℤ) * u * (y ^ (j.val : ℤ))⁻¹) * y ^ (i.val : ℤ) := by rw [hcomm]
        _ = u * y ^ ((i.val : ℤ) - j.val) := by rw [zpow_sub]; group
    have hd_ne1 : y ^ ((i.val : ℤ) - j.val) ≠ 1 := fun h1 => by
      have hdvd : (7 : ℤ) ∣ (i.val : ℤ) - j.val := by have h := orderOf_dvd_iff_zpow_eq_one.mpr h1; rw [hy_ord] at h; exact h
      have hi := i.isLt; have hj := j.isLt; obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq; exact hne (Fin.ext (by omega))
    have hd_ord7 : orderOf (y ^ ((i.val : ℤ) - j.val)) = 7 := by
      have h7 : (y ^ ((i.val : ℤ) - j.val)) ^ 7 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy7, one_zpow]
      have hd := orderOf_dvd_of_pow_eq_one h7
      have hne1 : orderOf (y ^ ((i.val : ℤ) - j.val)) ≠ 1 := fun h => hd_ne1 (orderOf_eq_one_iff.mp h)
      have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos (y ^ ((i.val : ℤ) - j.val))
      set o := orderOf (y ^ ((i.val : ℤ) - j.val)); interval_cases o <;> omega
    have hu_ord2 : orderOf u = 2 := by
      have hsq : u ^ 2 = 1 := by rw [sq]; exact hP2_elem P₀ u hu_P0
      have hd := orderOf_dvd_of_pow_eq_one hsq
      have hne1 : orderOf u ≠ 1 := fun h => hu_ne1 (orderOf_eq_one_iff.mp h)
      have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos u
      set o := orderOf u; interval_cases o <;> omega
    have h7_dvd8 : 7 ∣ 8 := by
      rw [← hcent_inv_8 u hu_ord2]
      have hle : Subgroup.zpowers (y ^ ((i.val : ℤ) - j.val)) ≤ Subgroup.centralizer ({u} : Set S) :=
        Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact hd_comm.symm)
      exact (by rw [Nat.card_zpowers, hd_ord7] : Nat.card (Subgroup.zpowers (y ^ ((i.val : ℤ) - j.val))) = 7) ▸ Subgroup.card_dvd_of_le hle
    exact absurd h7_dvd8 (by decide)
  -- Labeling `lbl : Fin 9 → Sylow 2 S`: `0 ↦ P₁`, `1..7 ↦ uk (k-1) • P₁`, `8 ↦ P₀`
  let lbl : Fin 9 → Sylow 2 S
    | ⟨0, _⟩ => P₁
    | ⟨1, _⟩ => uk 0 • P₁
    | ⟨2, _⟩ => uk 1 • P₁
    | ⟨3, _⟩ => uk 2 • P₁
    | ⟨4, _⟩ => uk 3 • P₁
    | ⟨5, _⟩ => uk 4 • P₁
    | ⟨6, _⟩ => uk 5 • P₁
    | ⟨7, _⟩ => uk 6 • P₁
    | ⟨8, _⟩ => P₀
  have hlbl_inj : Function.Injective lbl := by
    have hneP0 : ∀ g ∈ P₀.toSubgroup, g • P₁ ≠ P₀ := fun g hg heq => hP10_ne (by
      have h1 := congrArg (g⁻¹ • ·) heq; rw [inv_smul_smul] at h1
      exact h1.trans (Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem hg))))
    have heq_of_smul : ∀ a b : S, a ∈ P₀.toSubgroup → b ∈ P₀.toSubgroup → a • P₁ = b • P₁ → a = b := fun a b ha hb h => by
      by_contra hne
      have hba : b⁻¹ * a ≠ 1 := fun h1 => hne (inv_mul_eq_one.mp h1).symm
      have hfix : (b⁻¹ * a) • P₁ = P₁ := by rw [mul_smul, h, inv_smul_smul]
      exact hP10_ne (hP0_free _ (P₀.toSubgroup.mul_mem (P₀.toSubgroup.inv_mem hb) ha) hba P₁ hfix)
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      dsimp only [lbl] at hij
      first
      | exact hP10_ne hij
      | exact hP10_ne hij.symm
      | exact hneP0 _ (huk_P0 _) hij
      | exact hneP0 _ (huk_P0 _) hij.symm
      | exact huk_ne1 _ (heq_of_smul _ 1 (huk_P0 _) P₀.toSubgroup.one_mem (by simpa using hij))
      | exact huk_ne1 _ (heq_of_smul _ 1 (huk_P0 _) P₀.toSubgroup.one_mem (by simpa using hij.symm))
      | (have he := heq_of_smul _ _ (huk_P0 _) (huk_P0 _) hij
         exact absurd (hcj := h) (by decide))
      | (have he := heq_of_smul _ _ (huk_P0 _) (huk_P0 _) hij
         have := huk_inj (a₁ := ⟨_, by decide⟩) (a₂ := ⟨_, by decide⟩) he
         exact absurd this (by decide))
  let e9 : Fin 9 ≃ Sylow 2 S := Equiv.ofBijective lbl
    ((Fintype.bijective_iff_injective_and_card lbl).mpr ⟨hlbl_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn2_eq9]⟩)
  -- Conjugated action `φ : S →* Equiv.Perm (Fin 9)`
  let φ : S →* Equiv.Perm (Fin 9) := (permCongrMulEquiv e9.symm).toMonoidHom.comp (MulAction.toPermHom S (Sylow 2 S))
  have hφ_apply : ∀ (g : S) (i : Fin 9), lbl (φ g i) = g • lbl i := fun g i => by
    change e9 ((e9.symm (g • e9 i))) = g • e9 i
    exact e9.apply_symm_apply _
  have hφ_inj : Function.Injective φ := by
    have hker_ne : φ.ker ≠ ⊤ := by
      intro htop
      have h1 : lbl (φ u 0) = lbl 0 := by rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top u)]; rfl
      rw [hφ_apply] at h1
      exact hP10_ne (hP0_free u hu_P0 hu_ne1 P₁ h1)
    exact (MonoidHom.ker_eq_bot_iff φ).mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne)
  -- Check `φ y = y_p`!
  have hφ_y : φ y = y_p := by
    apply Equiv.ext; intro i; apply hlbl_inj; rw [hφ_apply]
    have hyP0 : y • P₀ = P₀ := Sylow.smul_eq_iff_mem_normalizer.mpr hy_N0
    have hyP1 : y • P₁ = P₁ := Sylow.smul_eq_iff_mem_normalizer.mpr hy_N1
    have hy_uk : ∀ k : ℕ, y • (uk k • P₁) = uk ((k + 1) % 7) • P₁ := fun k => by
      rw [huk_mod, ← mul_smul, show y * uk k = uk (k + 1) * y from by
        dsimp only [uk]; rw [pow_succ']; group, mul_smul, hyP1]
    fin_cases i
    · change y • P₁ = P₁; exact hyP1
    · change y • (uk 0 • P₁) = uk 1 • P₁; exact hy_uk 0
    · change y • (uk 1 • P₁) = uk 2 • P₁; exact hy_uk 1
    · change y • (uk 2 • P₁) = uk 3 • P₁; exact hy_uk 2
    · change y • (uk 3 • P₁) = uk 4 • P₁; exact hy_uk 3
    · change y • (uk 4 • P₁) = uk 5 • P₁; exact hy_uk 4
    · change y • (uk 5 • P₁) = uk 6 • P₁; exact hy_uk 5
    · change y • (uk 6 • P₁) = uk 0 • P₁; exact hy_uk 6
    · change y • P₀ = P₀; exact hyP0
  -- Check `φ u = u_p`!
  have hφ_u : φ u = u_p := by
    apply Equiv.ext; intro i; apply hlbl_inj; rw [hφ_apply]
    have hu_eq0 : u = uk 0 := by simp [uk]
    have huP0 : u • P₀ = P₀ := Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer hu_P0)
    -- Product identities from `uk ((3 + r) % 7) = uk (r % 7) * uk ((1 + r) % 7)`:
    have h01 : uk 0 * uk 1 = uk 3 := by have h := huk_shift 0; simpa using h.symm
    have h03 : uk 0 * uk 3 = uk 1 := by rw [← h01, ← mul_assoc, huk_sq 0, one_mul]
    have h06 : uk 0 * uk 6 = uk 2 := by
      have h := huk_shift 6; simp only [Nat.reduceAdd, Nat.reduceMod] at h
      rw [huk_comm 0 6]; exact h.symm
    have h02 : uk 0 * uk 2 = uk 6 := by rw [← h06, ← mul_assoc, huk_sq 0, one_mul]
    have h45 : uk 4 * uk 5 = uk 0 := by have h := huk_shift 4; simpa using h.symm
    have h04 : uk 0 * uk 4 = uk 5 := by rw [← h45, huk_comm 4 5, mul_assoc, huk_sq 4, mul_one]
    have h05 : uk 0 * uk 5 = uk 4 := by rw [← h04, ← mul_assoc, huk_sq 0, one_mul]
    fin_cases i
    · change u • P₁ = uk 0 • P₁; rw [hu_eq0]
    · change u • (uk 0 • P₁) = P₁; rw [← mul_smul, hu_eq0, huk_sq 0, one_smul]
    · change u • (uk 1 • P₁) = uk 3 • P₁; rw [← mul_smul, hu_eq0, h01]
    · change u • (uk 2 • P₁) = uk 6 • P₁; rw [← mul_smul, hu_eq0, h02]
    · change u • (uk 3 • P₁) = uk 1 • P₁; rw [← mul_smul, hu_eq0, h03]
    · change u • (uk 4 • P₁) = uk 5 • P₁; rw [← mul_smul, hu_eq0, h04]
    · change u • (uk 5 • P₁) = uk 4 • P₁; rw [← mul_smul, hu_eq0, h05]
    · change u • (uk 6 • P₁) = uk 2 • P₁; rw [← mul_smul, hu_eq0, h06]
    · change u • P₀ = P₀; exact huP0
  -- 9) Find involution `t ∈ N(H)` swapping `P₀ ↔ P₁` and fixing `lbl 1`, hence `φ t = t_p`!
  obtain ⟨P7_H, hH_le_P7⟩ := (IsPGroup.of_card (n := 1) (p := 7) (G := H) (by rw [pow_one, hH_card7])).exists_le_sylow
  have hH_eq_P7 : H = P7_H.toSubgroup := subgroup_eq_of_le_of_card_eq hH_le_P7 (hH_card7.trans (hP7_card P7_H).symm)
  let NH := Subgroup.normalizer (P7_H : Set S)
  have hNH14 : Nat.card NH = 14 := hN7_card P7_H
  let _ : Fintype NH := Fintype.ofFinite NH
  have h2_NH : 2 ∣ Fintype.card NH := by rw [← Nat.card_eq_fintype_card, hNH14]; decide
  obtain ⟨t1_sub, ht1_ord_sub⟩ := exists_prime_orderOf_dvd_card 2 h2_NH
  let t1 : S := t1_sub.1
  have ht1_ord : orderOf t1 = 2 := (orderOf_injective NH.subtype Subtype.val_injective t1_sub).trans ht1_ord_sub
  have ht1_sq : t1 * t1 = 1 := by have h := ht1_ord ▸ pow_orderOf_eq_one t1; simpa [sq] using h
  -- `t1` inverts `y` (`t1 * y * t1⁻¹ = y⁻¹`) because `t1 ∉ C(P7_H) = P7_H` and `t1^2 = 1`!
  have ht1_inv_y : t1 * y * t1⁻¹ = y⁻¹ := by
    have hy_in_P7 : y ∈ P7_H.toSubgroup := hH_eq_P7 ▸ ⟨hy_N0, hy_N1⟩
    have hty_in_P7 : t1 * y * t1⁻¹ ∈ P7_H.toSubgroup := (Subgroup.mem_normalizer_iff.mp t1_sub.2 y).mp hy_in_P7
    have hP7_eq_z : P7_H.toSubgroup = Subgroup.zpowers y :=
      (subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hy_in_P7) (by rw [Nat.card_zpowers, hy_ord, hP7_card P7_H])).symm
    rw [hP7_eq_z] at hty_in_P7
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hty_in_P7
    let k := (m % (7 : ℤ)).toNat
    have hk_lt : k < 7 := by
      have h1 := Int.emod_nonneg m (by decide : (7 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 7); omega
    have hk_eq : t1 * y * t1⁻¹ = y ^ k := by
      rw [← hm]
      have h1 := Int.emod_nonneg m (by decide : (7 : ℤ) ≠ 0)
      have heq : y ^ m = y ^ (m % (7 : ℤ)) := by rw [← zpow_mod_orderOf, hy_ord]; norm_cast
      rw [heq, ← zpow_natCast, Int.toNat_of_nonneg h1]
    have hsq_conj : y ^ (k * k) = y ^ 1 := by
      calc y ^ (k * k) = (y ^ k) ^ k := by rw [pow_mul]
        _ = (t1 * y * t1⁻¹) ^ k := by rw [← hk_eq]
        _ = t1 * y ^ k * t1⁻¹ := by rw [conj_pow]
        _ = t1 * (t1 * y * t1⁻¹) * t1⁻¹ := by rw [← hk_eq]
        _ = (t1 * t1) * y * (t1 * t1)⁻¹ := by rw [mul_inv_rev]; group
        _ = y ^ 1 := by rw [ht1_sq, one_mul, inv_one, mul_one, pow_one]
    have hmod : (k * k) % 7 = 1 := by
      have h := pow_eq_pow_iff_modEq.mp hsq_conj; rw [hy_ord] at h; exact h
    have hk_ne1 : k ≠ 1 := by
      intro hk1; rw [hk1, pow_one] at hk_eq
      have ht1_C : t1 ∈ Subgroup.centralizer (P7_H : Set S) := by
        rw [Subgroup.mem_centralizer_iff]; intro z hz
        have hz : z ∈ Subgroup.zpowers y := hP7_eq_z ▸ (show z ∈ P7_H.toSubgroup from hz)
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hc : y * t1 = t1 * y := by
          calc y * t1 = (t1 * y * t1⁻¹) * t1 := by rw [hk_eq]
            _ = t1 * y := by group
        exact (Commute.zpow_left hc r).eq
      rw [hC7_eq P7_H] at ht1_C
      have h2_7 : 2 ∣ 7 := (by rw [Nat.card_zpowers, ht1_ord] : Nat.card (Subgroup.zpowers t1) = 2) ▸
        hP7_card P7_H ▸ Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr ht1_C)
      exact absurd h2_7 (by decide)
    have hk6 : k = 6 := by interval_cases k <;> omega
    rw [hk_eq, hk6]
    exact eq_inv_of_mul_eq_one_right (by rw [← pow_succ', hy7])
  -- In `Fin 9`, `φ t1` preserves `{0, 8}` (the fixed points of `y_p`) and CANNOT fix `8` (else `t1 ∈ N0` would invert `y` inside `N0` of order 56, impossible since `t1 ∈ P₀` -> `t1` fixes `y`? No, `t1 ∈ N0` has order 2 so `t1 ∈ P₀`, so `t1` commutes with `P₀`, wait: `t1 * y * t1⁻¹ = y⁻¹` -> `φ t1` fixes `8` means `t1 ∈ N0`, so `t1 ∈ P₀` (unique Sylow 2 of `N0`), so `t1` fixes NO point of `{0..7}`, contradicting `t1` preserving `{0, 8}` -> `φ t1 0 = 0` -> `t1` fixes `P₁` -> `t1 ∈ H`, `2 ∣ 7` impossible!!)!
  have hφt1_conj : φ t1 * y_p * (φ t1)⁻¹ = y_p⁻¹ := by
    rw [← hφ_y, ← map_inv, ← map_mul, ← map_mul, ht1_inv_y, map_inv]
  have hφt1_sq : φ t1 * φ t1 = 1 := by rw [← map_mul, ht1_sq, map_one]
  have hφt1_fix_set : ∀ i : Fin 9, y_p i = i → y_p (φ t1 i) = φ t1 i := fun i hi => by
    have h1 : y_p⁻¹ (φ t1 i) = φ t1 (y_p i) := by
      have h := congrArg (fun p : Equiv.Perm (Fin 9) => p (φ t1 i)) hφt1_conj
      simpa [Equiv.Perm.mul_apply] using h.symm
    rw [hi] at h1
    have h2 := congrArg y_p h1
    simpa [Equiv.apply_symm_apply] using h2.symm
  have hφt1_8_ne8 : φ t1 8 ≠ 8 := by
    intro h8
    have h0 : φ t1 0 = 0 := by
      have hfix0 := hφt1_fix_set 0 rfl
      have hne : φ t1 0 ≠ 8 := fun h => absurd ((φ t1).injective (h.trans h8.symm)) (by decide)
      generalize hj : φ t1 0 = j at hfix0 hne ⊢
      fin_cases j
      · rfl
      · exact absurd hfix0 (by decide)
      · exact absurd hfix0 (by decide)
      · exact absurd hfix0 (by decide)
      · exact absurd hfix0 (by decide)
      · exact absurd hfix0 (by decide)
      · exact absurd hfix0 (by decide)
      · exact absurd hfix0 (by decide)
      · exact (hne rfl).elim
    have ht1_H : t1 ∈ H := ⟨Sylow.smul_eq_iff_mem_normalizer.mp (by rw [← hφ_apply t1 8, h8]),
                            Sylow.smul_eq_iff_mem_normalizer.mp (by rw [← hφ_apply t1 0, h0])⟩
    have h2_7 : 2 ∣ 7 := (by rw [Nat.card_zpowers, ht1_ord] : Nat.card (Subgroup.zpowers t1) = 2) ▸
      hH_card7 ▸ Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr ht1_H)
    exact absurd h2_7 (by decide)
  have hφt1_8 : φ t1 8 = 0 := by
    have hfix8 := hφt1_fix_set 8 rfl
    generalize hj : φ t1 8 = j at hfix8 hφt1_8_ne8 ⊢
    fin_cases j
    · rfl
    · exact absurd hfix8 (by decide)
    · exact absurd hfix8 (by decide)
    · exact absurd hfix8 (by decide)
    · exact absurd hfix8 (by decide)
    · exact absurd hfix8 (by decide)
    · exact absurd hfix8 (by decide)
    · exact absurd hfix8 (by decide)
    · exact (hφt1_8_ne8 rfl).elim
  have hφt1_0 : φ t1 0 = 8 := by
    have h := congrArg (φ t1) hφt1_8
    rw [← Equiv.Perm.mul_apply, hφt1_sq] at h; exact h.symm
  -- Find `k : Fin 7` such that `t := y ^ k * t1 * (y ^ k)⁻¹` has `φ t 1 = 1` -> `φ t = t_p`!
  have ht_exists : ∃ t : S, φ t = t_p := by
    have h1_val : φ t1 1 ≠ 0 ∧ φ t1 1 ≠ 8 :=
      ⟨fun h => absurd ((φ t1).injective (h.trans hφt1_8.symm)) (by decide),
       fun h => absurd ((φ t1).injective (h.trans hφt1_0.symm)) (by decide)⟩
    -- For each possible value `φ t1 1 ∈ {1, 2, 3, 4, 5, 6, 7}`, pick `k : ℕ` so `φ (y ^ k * t1) 1 = 1`!
    -- Even better: `t := y ^ m * t1` ALWAYS satisfies `t * y * t⁻¹ = y⁻¹` and `t^2 = 1`!
    have h_step : ∀ m : ℕ, ∃ t : S, φ t = y_p ^ m * φ t1 := fun m =>
      ⟨y ^ m * t1, by rw [map_mul, map_pow, hφ_y]⟩
    -- Pick `m` so `(y_p ^ m * φ t1) 1 = 1`, then check `(y_p ^ m * φ t1) = t_p`!
    have hm_exists : ∃ m : ℕ, (y_p ^ m * φ t1) 1 = 1 := by
      generalize hv : φ t1 1 = v
      have hv1 : v ≠ 0 := hv ▸ h1_val.1
      have hv8 : v ≠ 8 := hv ▸ h1_val.2
      fin_cases v
      · exact (hv1 rfl).elim
      · exact ⟨0, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact ⟨6, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact ⟨5, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact ⟨4, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact ⟨3, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact ⟨2, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact ⟨1, by rw [Equiv.Perm.mul_apply, hv]; decide⟩
      · exact (hv8 rfl).elim
    obtain ⟨m, hm1⟩ := hm_exists
    obtain ⟨t, hφt⟩ := h_step m
    refine ⟨t, ?_⟩
    rw [hφt]
    have hpy_pow : ∀ k : ℕ, (y_p ^ k) 0 = 0 ∧ (y_p ^ k) 8 = 8 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hy0 : y_p 0 = 0 := by decide
        have hy8 : y_p 8 = 8 := by decide
        simp [pow_succ', Equiv.Perm.mul_apply, ih.1, ih.2, hy0, hy8]
    have hq_conj : (y_p ^ m * φ t1) * y_p * (y_p ^ m * φ t1)⁻¹ = y_p⁻¹ := by
      calc (y_p ^ m * φ t1) * y_p * (y_p ^ m * φ t1)⁻¹
          = y_p ^ m * (φ t1 * y_p * (φ t1)⁻¹) * (y_p ^ m)⁻¹ := by rw [mul_inv_rev]; group
        _ = y_p ^ m * y_p⁻¹ * (y_p ^ m)⁻¹ := by rw [hφt1_conj]
        _ = y_p⁻¹ := by
          have hc : Commute (y_p ^ m) y_p⁻¹ := (Commute.refl y_p).pow_left m |>.inv_right
          rw [hc.eq]; group
    have hq_step : ∀ x : Fin 9, (y_p ^ m * φ t1) (y_p x) = y_p⁻¹ ((y_p ^ m * φ t1) x) := fun x => by
      have h := congrArg (fun p : Equiv.Perm (Fin 9) => p ((y_p ^ m * φ t1) x)) hq_conj
      simpa [Equiv.Perm.mul_apply] using h
    have h0 : (y_p ^ m * φ t1) 0 = 8 := by simp [Equiv.Perm.mul_apply, hφt1_0, (hpy_pow m).2]
    have h8 : (y_p ^ m * φ t1) 8 = 0 := by simp [Equiv.Perm.mul_apply, hφt1_8, (hpy_pow m).1]
    have h1 : (y_p ^ m * φ t1) 1 = 1 := hm1
    have h2 : (y_p ^ m * φ t1) 2 = 7 := by have h := hq_step 1; rw [show y_p 1 = 2 by decide, h1, show y_p⁻¹ 1 = 7 by decide] at h; exact h
    have h3 : (y_p ^ m * φ t1) 3 = 6 := by have h := hq_step 2; rw [show y_p 2 = 3 by decide, h2, show y_p⁻¹ 7 = 6 by decide] at h; exact h
    have h4 : (y_p ^ m * φ t1) 4 = 5 := by have h := hq_step 3; rw [show y_p 3 = 4 by decide, h3, show y_p⁻¹ 6 = 5 by decide] at h; exact h
    have h5 : (y_p ^ m * φ t1) 5 = 4 := by have h := hq_step 4; rw [show y_p 4 = 5 by decide, h4, show y_p⁻¹ 5 = 4 by decide] at h; exact h
    have h6 : (y_p ^ m * φ t1) 6 = 3 := by have h := hq_step 5; rw [show y_p 5 = 6 by decide, h5, show y_p⁻¹ 4 = 3 by decide] at h; exact h
    have h7 : (y_p ^ m * φ t1) 7 = 2 := by have h := hq_step 6; rw [show y_p 6 = 7 by decide, h6, show y_p⁻¹ 3 = 2 by decide] at h; exact h
    apply Equiv.ext; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  obtain ⟨t, hφ_t⟩ := ht_exists
  -- 10) Show `Subgroup.closure {u, y, t} = ⊤`, hence `φ.range = PSL2_8_Model` and `S ≃* PSL2_8_Model`!
  let G : Subgroup S := Subgroup.closure ({u, y, t} : Set S)
  have hu_G : u ∈ G := Subgroup.subset_closure (by simp)
  have hy_G : y ∈ G := Subgroup.subset_closure (by simp)
  have ht_G : t ∈ G := Subgroup.subset_closure (by simp)
  have hP0_le_G : P₀.toSubgroup ≤ G := by
    -- All `7` non-identity elements `uk 0..6` lie in `G`!
    have huk_G : ∀ k : ℕ, uk k ∈ G := fun k =>
      G.mul_mem (G.mul_mem (G.pow_mem hy_G k) hu_G) (G.inv_mem (G.pow_mem hy_G k))
    have hcard_inf : 8 ≤ Nat.card (P₀.toSubgroup ⊓ G : Subgroup S) := by
      let f8 : Option (Fin 7) → (P₀.toSubgroup ⊓ G : Subgroup S)
        | none => ⟨1, P₀.toSubgroup.one_mem, G.one_mem⟩
        | some k => ⟨uk k.val, huk_P0 k.val, huk_G k.val⟩
      have hf8_inj : Function.Injective f8 := by
        rintro (a | a) (b | b) h
        · rfl
        · exact (huk_ne1 b.val (congrArg Subtype.val h).symm).elim
        · exact (huk_ne1 a.val (congrArg Subtype.val h)).elim
        · exact congrArg some (huk_inj (congrArg Subtype.val h))
      have hle := Fintype.card_le_of_injective f8 hf8_inj
      rw [Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle; exact hle
    have hle : Nat.card (P₀.toSubgroup ⊓ G : Subgroup S) ≤ 8 := by
      have h := Subgroup.card_le_of_le (inf_le_left : P₀.toSubgroup ⊓ G ≤ P₀.toSubgroup)
      rwa [show Nat.card P₀.toSubgroup = 8 from hP2_card P₀] at h
    have heq := subgroup_eq_of_le_of_card_eq (inf_le_left : P₀.toSubgroup ⊓ G ≤ P₀.toSubgroup)
      ((le_antisymm hle hcard_inf).trans (hP2_card P₀).symm)
    exact heq ▸ inf_le_right
  have h56_dvd_G : 56 ∣ Nat.card G := by
    have h8 : 8 ∣ Nat.card G := hP2_card P₀ ▸ Subgroup.card_dvd_of_le hP0_le_G
    have h7 : 7 ∣ Nat.card G := (by rw [Nat.card_zpowers, hy_ord] : Nat.card (Subgroup.zpowers y) = 7) ▸
      Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hy_G)
    exact (by decide : Nat.Coprime 8 7).mul_dvd_of_dvd_of_dvd h8 h7
  have hG_gt56 : 56 < Nat.card G := by
    by_contra hle56
    have h56 : Nat.card G = 56 := le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h56_dvd_G)
    -- Then `G` would be `N0` (`|N0| = 56`), contradicting `t ∈ G` and `t ∉ N0` (since `φ t 8 = 0 ≠ 8`)!
    have hN0_le_G : N0 ≤ G := by
      -- `⟨P₀, y⟩ ≤ N0` has card 56, so `N0 = ⟨P₀, y⟩ ≤ G`!
      let K : Subgroup S := P₀.toSubgroup ⊔ Subgroup.zpowers y
      have hK_le_N0 : K ≤ N0 := sup_le P₀.le_normalizer (Subgroup.zpowers_le.mpr hy_N0)
      have hK_le_G : K ≤ G := sup_le hP0_le_G (Subgroup.zpowers_le.mpr hy_G)
      have h8K : 8 ∣ Nat.card K := hP2_card P₀ ▸ Subgroup.card_dvd_of_le le_sup_left
      have h7K : 7 ∣ Nat.card K := (by rw [Nat.card_zpowers, hy_ord] : Nat.card (Subgroup.zpowers y) = 7) ▸
        Subgroup.card_dvd_of_le le_sup_right
      have h56K : 56 ∣ Nat.card K := (by decide : Nat.Coprime 8 7).mul_dvd_of_dvd_of_dvd h8K h7K
      have hK_eq_N0 : K = N0 := subgroup_eq_of_le_of_card_eq hK_le_N0
        (le_antisymm (hN2_card P₀ ▸ Subgroup.card_le_of_le hK_le_N0) (hN2_card P₀ ▸ Nat.le_of_dvd Nat.card_pos h56K))
      exact hK_eq_N0 ▸ hK_le_G
    have hN0_eq_G : N0 = G := subgroup_eq_of_le_of_card_eq hN0_le_G ((hN2_card P₀).trans h56.symm)
    have ht_N0 : t ∈ N0 := hN0_eq_G.symm ▸ ht_G
    have h8 : lbl (φ t 8) = lbl 8 := (hφ_apply t 8).trans (Sylow.smul_eq_iff_mem_normalizer.mpr ht_N0)
    rw [hφ_t] at h8
    have h8' : t_p 8 = 8 := hlbl_inj h8; revert h8'; decide
  have hG_top : G = ⊤ := by
    by_contra hne_top
    have hle63 := proper_card_le_63 hnc hcard G hne_top
    obtain ⟨m, hm⟩ := h56_dvd_G
    omega
  have hrange : φ.range = PSL2_8_Model := by
    have h1 : φ.range = G.map φ := by rw [hG_top]; ext x; simp
    rw [h1]
    change (Subgroup.closure ({u, y, t} : Set S)).map φ = Subgroup.closure ({u_p, y_p, t_p} : Set (Equiv.Perm (Fin 9)))
    rw [MonoidHom.map_closure]
    congr 1
    ext p
    simp [hφ_u, hφ_y, hφ_t, eq_comm]
  exact ⟨(MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr hrange)⟩

end OMA.SimpleOrder504

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro S₁ S₂ _ _ _ _ _ _ hnc₁ hnc₂ hcard₁ hcard₂
  obtain ⟨e₁⟩ := OMA.SimpleOrder504.iso_psl2_8_model S₁ hnc₁ hcard₁
  obtain ⟨e₂⟩ := OMA.SimpleOrder504.iso_psl2_8_model S₂ hnc₂ hcard₂
  exact ⟨e₁.trans e₂.symm⟩
