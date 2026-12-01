import OMAStatements.S_mo_165316
import Mathlib

namespace OMA.Mo165316

open scoped commutatorElement

/-- The group `SL(2, 3)`. -/
abbrev K := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

/-- An element of order `6`; its centralizer is the abelian maximal subgroup. -/
def g : K := ⟨!![2, 2; 0, 2], by decide⟩
def e : K := ⟨!![1, 1; 0, 1], by decide⟩
def f : K := ⟨!![1, 0; 1, 1], by decide⟩
def fi : K := ⟨!![1, 0; 2, 1], by decide⟩

lemma cent_comm : ∀ a b : K, a * g = g * a → b * g = g * b → a * b = b * a := by decide

lemma card7 : ∀ a : K, ¬ a * g = g * a →
    ((Finset.univ.filter fun x : K => x * g = g * x) ∪ {a}).card = 7 := by decide

lemma card13 : (Finset.univ.filter fun x : K => x ^ 3 = 1 ∨ x * g = g * x ∨ x = e * f).card = 13 := by
  decide

lemma cardK : Nat.card K = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma comm_ne : ⁅⁅e, f⁆, ⁅e, fi⁆⁆ ≠ 1 := by decide

lemma L_top (L : Subgroup K) (hC : ∀ x : K, x * g = g * x → x ∈ L) (a : K)
    (ha : ¬ a * g = g * a) (haL : a ∈ L) : L = ⊤ := by
  have hdvd : Nat.card L ∣ 24 := by
    have := Subgroup.card_subgroup_dvd_card L
    rwa [cardK] at this
  have h3 : 3 ∣ Nat.card L := by
    have hmem : g ^ 2 ∈ L := hC _ (by decide)
    have ho : orderOf (g ^ 2) = 3 := orderOf_eq_prime (by decide) (by decide)
    have hd := Subgroup.orderOf_dvd_natCard L hmem
    rwa [ho] at hd
  have h2 : 2 ∣ Nat.card L := by
    have hmem : g ^ 3 ∈ L := hC _ (by decide)
    have ho : orderOf (g ^ 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hd := Subgroup.orderOf_dvd_natCard L hmem
    rwa [ho] at hd
  have hL : Nat.card L = (L : Set K).ncard := Nat.card_coe_set_eq (L : Set K)
  have h7 : 7 ≤ Nat.card L := by
    have hsub : (((Finset.univ.filter fun x : K => x * g = g * x) ∪ {a} : Finset K) : Set K) ⊆
        (L : Set K) := by
      intro x hx
      simp only [Finset.coe_union, Finset.coe_filter, Finset.coe_singleton, Set.mem_union,
        Finset.mem_univ, true_and, Set.mem_singleton_iff] at hx
      rcases hx with hx | rfl
      · exact hC x hx
      · exact haL
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, card7 a ha] at this
    omega
  have hle : Nat.card L ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd
  have hcases : Nat.card L = 12 ∨ Nat.card L = 24 := by
    revert hdvd h3 h2 h7 hle
    generalize Nat.card L = c
    intro hdvd h3 h2 h7 hle
    interval_cases c <;> omega
  rcases hcases with h12 | h24
  · exfalso
    have hidx : L.index = 2 := by
      have := L.index_mul_card
      rw [h12, cardK] at this
      omega
    have hsq : ∀ x : K, x ^ 3 = 1 → x ∈ L := by
      intro x hx
      have hm := Subgroup.mul_self_mem_of_index_two hidx (x * x)
      have e4 : x * x * (x * x) = x := by
        calc x * x * (x * x) = x ^ 3 * x := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = x := by rw [hx, one_mul]
      rwa [e4] at hm
    have hsub : ((Finset.univ.filter fun x : K => x ^ 3 = 1 ∨ x * g = g * x ∨ x = e * f :
        Finset K) : Set K) ⊆ (L : Set K) := by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      rcases hx with hx | hx | rfl
      · exact hsq x hx
      · exact hC x hx
      · exact L.mul_mem (hsq e (by decide)) (hsq f (by decide))
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, card13] at this
    omega
  · exact Subgroup.eq_top_of_card_eq L (by rw [h24, cardK])

variable {A : Type*} [CommGroup A]

/-- The abelian maximal subgroup `C(g) × A` of `SL(2, 3) × A`. -/
def M : Subgroup (K × A) := (Subgroup.centralizer {g}).prod ⊤

lemma mem_M (c : K) (y : A) : ((c, y) : K × A) ∈ (M (A := A)) ↔ c * g = g * c := by
  simp only [M, Subgroup.mem_prod, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_top,
    and_true]

lemma M_comm : IsMulCommutative (M (A := A)) := by
  rw [isMulCommutative_iff]
  rintro ⟨⟨a, x⟩, ha⟩ ⟨⟨b, y⟩, hb⟩
  rw [mem_M] at ha hb
  apply Subtype.ext
  show ((a, x) : K × A) * (b, y) = (b, y) * (a, x)
  rw [Prod.mk_mul_mk, Prod.mk_mul_mk, cent_comm a b ha hb, mul_comm x y]

lemma M_coatom : IsCoatom (M (A := A)) := by
  constructor
  · intro h
    have hm : ((f, 1) : K × A) ∈ (M (A := A)) := h ▸ Subgroup.mem_top _
    rw [mem_M] at hm
    exact absurd hm (by decide)
  · intro H hMH
    obtain ⟨⟨a, x⟩, hxH, hxM⟩ := SetLike.exists_of_lt hMH
    have ha : ¬ a * g = g * a := fun ha => hxM ((mem_M a x).mpr ha)
    have hinM : ∀ (c : K) (y : A), c * g = g * c → ((c, y) : K × A) ∈ H :=
      fun c y hc => hMH.le ((mem_M c y).mpr hc)
    have h1g : (1 : K) * g = g * 1 := by rw [one_mul, mul_one]
    let L : Subgroup K := H.comap (MonoidHom.inl K A)
    have hC : ∀ c : K, c * g = g * c → c ∈ L := fun c hc => hinM c 1 hc
    have haL : a ∈ L := by
      show ((a, 1) : K × A) ∈ H
      have e1 : ((a, 1) : K × A) = (a, x) * (1, x⁻¹) := by
        rw [Prod.mk_mul_mk, mul_one, mul_inv_cancel]
      rw [e1]
      exact H.mul_mem hxH (hinM 1 x⁻¹ h1g)
    have hLt := L_top L hC a ha haL
    rw [eq_top_iff]
    rintro ⟨b, y⟩ -
    have hb : ((b, 1) : K × A) ∈ H := by
      have : b ∈ L := hLt ▸ Subgroup.mem_top b
      exact this
    have e2 : ((b, y) : K × A) = (b, 1) * (1, y) := by
      rw [Prod.mk_mul_mk, mul_one, one_mul]
    rw [e2]
    exact H.mul_mem hb (hinM 1 y h1g)

lemma not_metabelian : derivedSeries (K × A) 2 ≠ ⊥ := by
  intro h
  have h1 : ∀ u v : K, ((⁅u, v⁆, 1) : K × A) ∈ derivedSeries (K × A) 1 := by
    intro u v
    rw [derivedSeries_succ, derivedSeries_zero]
    have := Subgroup.commutator_mem_commutator (Subgroup.mem_top ((u, 1) : K × A))
      (Subgroup.mem_top ((v, 1) : K × A))
    convert this using 1
    simp [commutatorElement_def]
  have h2 : ((⁅⁅e, f⁆, ⁅e, fi⁆⁆, 1) : K × A) ∈ derivedSeries (K × A) 2 := by
    rw [derivedSeries_succ]
    have := Subgroup.commutator_mem_commutator (h1 e f) (h1 e fi)
    convert this using 1
    simp [commutatorElement_def]
  rw [h, Subgroup.mem_bot] at h2
  exact comm_ne (congrArg Prod.fst h2)

end OMA.Mo165316

open OMA.Mo165316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := by
  intro h
  have := h (K × Multiplicative (ULift ℤ)) ⟨M, M_coatom, M_comm⟩
  exact not_metabelian this.2
