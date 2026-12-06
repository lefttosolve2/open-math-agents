import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R1.H1.R1.H2`:
eventually in `m`, every odd prime power `q = p ^ a < 2 ^ (m - 1)` satisfies
`g q * q ^ (Nat.log 2 q) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))`.

1. Elementary central-series upper bound for finite `p`-groups: every group `G` of order `p ^ a`
   admits a central basis `x : Fin a → G` generating a normal series `1 = H₀ ◁ H₁ ◁ … ◁ Hₐ = G`
   with `|Hₖ| = p ^ k`, `(xₖ)^p ∈ Hₖ`, and `[G, xₖ] ≤ Hₖ`. Each element of `Hₖ` has a unique normal
   form `x₀^(e₀) ⋯ x_{k-1}^(e_{k-1})`, and the tuple of power words `(xₖ)^p ∈ Hₖ` and commutator
   words `[xₖ, xⱼ] ∈ Hⱼ` (`j < k`) determines `G` up to isomorphism, proving
   `g (p ^ a) ≤ p ^ (∑ k < a, k * (k + 1) / 2) = p ^ ((a ^ 3 - a) / 6)`.
2. For odd prime `p ≥ 3` with `p ^ a < 2 ^ (m - 1)`, `2 ^ 30 < 3 ^ 19` forces `30 * a < 19 * (m - 1)`,
   giving `g (p ^ a) ^ 6 ≤ 2 ^ ((m - 1) * a ^ 2)` with cubic exponent coefficient
   `361 / 5400 < 400 / 5400 = 2 / 27`, strictly below Higman's lower bound on `g (2 ^ (m - 2))`
   for all `m ≥ 300`.

Credits:
- Higman lower bound `higman_lower`: adapted from
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean` (@jakearlen879).
-/

open CategoryTheory Filter Finset Erdos1160
open scoped BigOperators commutatorElement

namespace Erdos1160.R2H2R2H3R1H1H2

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

lemma finiteGrp_iso_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) :
    Nonempty (X ≅ Y) :=
  ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := X.toGrp) (Y := Y.toGrp) e)⟩

lemma card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv f)
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

/-- A central basis of a `p`-group `G` of order `p ^ a`. -/
structure CentralBasis (G : Type) [Group G] (p a : ℕ) where
  x : Fin a → G
  H : ℕ → Subgroup G
  hH_eq : ∀ k ≤ a, H k = Subgroup.closure {g : G | ∃ i : Fin a, i.val < k ∧ x i = g}
  hH_norm : ∀ k ≤ a, (H k).Normal
  hH_card : ∀ k ≤ a, Nat.card (H k) = p ^ k
  hpow : ∀ i : Fin a, (x i) ^ p ∈ H i.val
  hcomm : ∀ (i : Fin a) (g : G), g * x i * g⁻¹ * (x i)⁻¹ ∈ H i.val

lemma CentralBasis.H_mono {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ a) : cb.H j ≤ cb.H k := by
  rw [cb.hH_eq j (hjk.trans hk), cb.hH_eq k hk]
  apply Subgroup.closure_mono
  rintro g ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi hjk, rfl⟩

lemma CentralBasis.H_zero {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a) :
    cb.H 0 = ⊥ := by
  rw [cb.hH_eq 0 (Nat.zero_le a)]
  have hempty : {g : G | ∃ i : Fin a, i.val < 0 ∧ cb.x i = g} = ∅ := by
    ext g; simp
  rw [hempty, Subgroup.closure_empty]

lemma CentralBasis.mem_H_succ {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a)
    (i : Fin a) : cb.x i ∈ cb.H (i.val + 1) := by
  rw [cb.hH_eq (i.val + 1) i.isLt]
  exact Subgroup.subset_closure ⟨i, Nat.lt_succ_self i.val, rfl⟩

lemma CentralBasis.not_mem_H {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (i : Fin a) : cb.x i ∉ cb.H i.val := by
  intro hx
  have hle : cb.H (i.val + 1) ≤ cb.H i.val := by
    rw [cb.hH_eq (i.val + 1) i.isLt]
    rw [Subgroup.closure_le]
    rintro g ⟨j, hj, rfl⟩
    by_cases hji : j.val < i.val
    · rw [cb.hH_eq i.val (Nat.le_of_lt i.isLt)]
      exact Subgroup.subset_closure ⟨j, hji, rfl⟩
    · have heq : j = i := Fin.ext (by omega)
      subst heq; exact hx
  have hcard_le : Nat.card (cb.H (i.val + 1)) ≤ Nat.card (cb.H i.val) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
  rw [cb.hH_card (i.val + 1) i.isLt, cb.hH_card i.val (Nat.le_of_lt i.isLt), pow_succ] at hcard_le
  have hpos : 0 < p ^ i.val := pow_pos hp.pos _
  have hgt : 1 < p := hp.one_lt
  nlinarith

lemma exists_centralBasis {p : ℕ} (hp : p.Prime) :
    ∀ (a : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = p ^ a →
      Nonempty (CentralBasis G p a) := by
  intro a
  induction a with
  | zero =>
    intro G _ _ hG
    refine ⟨{
      x := Fin.elim0
      H := fun _ => ⊥
      hH_eq := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        have he : {g : G | ∃ i : Fin 0, i.val < 0 ∧ Fin.elim0 i = g} = ∅ := by
          ext g; simp
        rw [he, Subgroup.closure_empty]
      hH_norm := fun _ _ => inferInstance
      hH_card := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; simp
      hpow := fun i => Fin.elim0 i
      hcomm := fun i => Fin.elim0 i
    }⟩
  | succ a ih =>
    intro G _ _ hG
    classical
    letI : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := IsPGroup.of_card hG
    have hntG : Nontrivial G :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; exact one_lt_pow₀ hp.one_lt (by omega))
    have hntZ : Nontrivial ↥(Subgroup.center G) := hpg.center_nontrivial
    have hZ_dvd : Nat.card ↥(Subgroup.center G) ∣ p ^ (a + 1) :=
      hG ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
    obtain ⟨c, hc_le, hZ_card⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
    have hc_pos : 1 ≤ c := by
      have h1 : 1 < Nat.card ↥(Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hntZ
      rw [hZ_card] at h1
      by_contra h0
      have hc0 : c = 0 := by omega
      subst hc0; simp at h1
    have hpZ : p ∣ Nat.card ↥(Subgroup.center G) := by
      rw [hZ_card]; exact dvd_pow_self p (by omega)
    obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Subgroup.center G)) p hpZ
    let z : G := z₀.val
    have hz_mem : z ∈ Subgroup.center G := z₀.2
    have hz_ord : orderOf z = p := by
      simpa only [z, Subgroup.orderOf_coe] using hz₀_ord
    let Z : Subgroup G := Subgroup.zpowers z
    have hZ_le_center : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz_mem
    haveI hZ_norm : Z.Normal := ⟨fun n hn g => by
      have hc : g * n = n * g := Subgroup.mem_center_iff.mp (hZ_le_center hn) g
      rw [hc, mul_inv_cancel_right]
      exact hn⟩
    have hZ_ord : Nat.card Z = p := by rw [Nat.card_zpowers, hz_ord]
    have hQ_card : Nat.card (G ⧸ Z) = p ^ a := by
      have hm := Subgroup.index_mul_card Z
      rw [Subgroup.index_eq_card, hZ_ord, hG, pow_succ] at hm
      exact Nat.eq_of_mul_eq_mul_right hp.pos hm
    obtain ⟨cbQ⟩ := ih (G ⧸ Z) hQ_card
    let π : G →* G ⧸ Z := QuotientGroup.mk' Z
    have hlift : ∀ j : Fin a, ∃ g : G, π g = cbQ.x j :=
      fun j => QuotientGroup.mk'_surjective Z (cbQ.x j)
    let x : Fin (a + 1) → G := fun i =>
      if h : i.val = 0 then z
      else (hlift ⟨i.val - 1, by have := i.isLt; omega⟩).choose
    have hx0 : x ⟨0, Nat.succ_pos a⟩ = z := by simp [x]
    have hxs (j : Fin a) : π (x j.succ) = cbQ.x j := by
      have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
      dsimp only [x]
      rw [dif_neg hne]
      exact (hlift j).choose_spec
    let H : ℕ → Subgroup G := fun k =>
      if k = 0 then ⊥ else (cbQ.H (k - 1)).comap π
    have hH_eq : ∀ k ≤ a + 1, H k = Subgroup.closure {g : G | ∃ i : Fin (a + 1), i.val < k ∧ x i = g} := by
      intro k hk
      cases k with
      | zero =>
        simp only [H, ↓reduceIte]
        have he : {g : G | ∃ i : Fin (a + 1), i.val < 0 ∧ x i = g} = ∅ := by ext g; simp
        rw [he, Subgroup.closure_empty]
      | succ k =>
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        apply le_antisymm
        · intro g hg
          have hmemQ : π g ∈ cbQ.H k := hg
          rw [cbQ.hH_eq k (by omega)] at hmemQ
          have himg : Subgroup.map π (Subgroup.closure {u : G | ∃ i : Fin (a + 1), i.val < k + 1 ∧ x i = u}) =
              Subgroup.closure {v : G ⧸ Z | ∃ j : Fin a, j.val < k ∧ cbQ.x j = v} := by
            rw [MonoidHom.map_closure]
            apply le_antisymm
            · rw [Subgroup.closure_le]
              rintro _ ⟨u, ⟨i, hi, rfl⟩, rfl⟩
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
                rw [hi_eq, hx0]
                have hker : π z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
                rw [hker]; exact Subgroup.one_mem _
              · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
                have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
                rw [hi_eq, hxs j]
                exact Subgroup.subset_closure ⟨j, by simp [j]; omega, rfl⟩
            · rw [Subgroup.closure_le]
              rintro v ⟨j, hj, rfl⟩
              exact Subgroup.subset_closure ⟨x j.succ, ⟨j.succ, by simp; omega, rfl⟩, hxs j⟩
          rw [← himg] at hmemQ
          obtain ⟨u, hu_mem, hu_eq⟩ := hmemQ
          have hdiff : g * u⁻¹ ∈ Z := by
            rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker]
            change π (g * u⁻¹) = 1
            rw [map_mul, map_inv, hu_eq, mul_inv_cancel]
          have hZ_le : Z ≤ Subgroup.closure {u : G | ∃ i : Fin (a + 1), i.val < k + 1 ∧ x i = u} := by
            rw [Subgroup.zpowers_le]
            exact Subgroup.subset_closure ⟨⟨0, Nat.succ_pos a⟩, Nat.succ_pos k, hx0⟩
          have hgu := Subgroup.mul_mem _ (hZ_le hdiff) hu_mem
          simpa [mul_assoc] using hgu
        · rw [Subgroup.closure_le]
          rintro g ⟨i, hi, rfl⟩
          change π (x i) ∈ cbQ.H k
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
            rw [hi_eq, hx0]
            have hker : π z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
            rw [hker]; exact Subgroup.one_mem _
          · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
            have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
            rw [hi_eq, hxs j, cbQ.hH_eq k (by omega)]
            exact Subgroup.subset_closure ⟨j, by simp [j]; omega, rfl⟩
    have hH_norm : ∀ k ≤ a + 1, (H k).Normal := by
      intro k hk
      cases k with
      | zero => simp only [H, ↓reduceIte]; infer_instance
      | succ k =>
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        letI : (cbQ.H k).Normal := cbQ.hH_norm k (by omega)
        exact Subgroup.Normal.comap inferInstance π
    have hH_card : ∀ k ≤ a + 1, Nat.card (H k) = p ^ k := by
      intro k hk
      cases k with
      | zero => simp [H]
      | succ k =>
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        let K := (cbQ.H k).comap π
        let f : K →* cbQ.H k :=
          { toFun := fun g => ⟨π g.val, g.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun u v => Subtype.ext (map_mul π u.val v.val) }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, hq⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
          exact ⟨⟨g, hq⟩, rfl⟩
        have hker_card : Nat.card f.ker = p := by
          let eZ : f.ker ≃ Z :=
            { toFun := fun u => ⟨u.1.1, by
                have h1 : π u.1.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp u.2)
                exact (QuotientGroup.eq_one_iff u.1.1).mp h1⟩
              invFun := fun v => ⟨⟨v.1, by
                have hv1 : π v.1 = 1 := (QuotientGroup.eq_one_iff v.1).mpr v.2
                change π v.1 ∈ cbQ.H k
                rw [hv1]; exact Subgroup.one_mem _⟩,
                Subtype.ext (show π v.1 = 1 from (QuotientGroup.eq_one_iff v.1).mpr v.2)⟩
              left_inv := fun u => by ext; rfl
              right_inv := fun v => by ext; rfl }
          rw [Nat.card_congr eZ, hZ_ord]
        have hquot_card : Nat.card (K ⧸ f.ker) = p ^ k := by
          have e := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
          rw [Nat.card_congr e.toEquiv, cbQ.hH_card k (by omega)]
        have hm := Subgroup.index_mul_card f.ker
        rw [Subgroup.index_eq_card, hquot_card, hker_card, ← pow_succ] at hm
        exact hm.symm
    have hpow : ∀ i : Fin (a + 1), (x i) ^ p ∈ H i.val := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
        rw [hi0, hi_eq, hx0]
        simp only [H, ↓reduceIte, Subgroup.mem_bot]
        rw [← hz_ord, pow_orderOf_eq_one]
      · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
        have hval : i.val = j.val + 1 := by simp [j]; omega
        rw [hval, hi_eq]
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change π ((x j.succ) ^ p) ∈ cbQ.H j.val
        rw [map_pow, hxs j]
        exact cbQ.hpow j
    have hcomm : ∀ (i : Fin (a + 1)) (g : G), g * x i * g⁻¹ * (x i)⁻¹ ∈ H i.val := by
      intro i g
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
        rw [hi0, hi_eq, hx0]
        simp only [H, ↓reduceIte, Subgroup.mem_bot]
        have hzg : g * z = z * g := Subgroup.mem_center_iff.mp hz_mem g
        calc g * z * g⁻¹ * z⁻¹ = (z * g) * g⁻¹ * z⁻¹ := by rw [hzg]
          _ = 1 := by group
      · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
        have hval : i.val = j.val + 1 := by simp [j]; omega
        rw [hval, hi_eq]
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change π (g * x j.succ * g⁻¹ * (x j.succ)⁻¹) ∈ cbQ.H j.val
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hxs j]
        exact cbQ.hcomm j (π g)
    exact ⟨⟨x, H, hH_eq, hH_norm, hH_card, hpow, hcomm⟩⟩

/-- Normal-form evaluation `e ↦ x₀^(e₀) ⋯ x_{k-1}^(e_{k-1})`. -/
def eval {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a) :
    (k : ℕ) → k ≤ a → (Fin k → Fin p) → G
  | 0, _, _ => 1
  | k + 1, hk, e =>
      eval cb k (Nat.le_of_succ_le hk) (fun j => e j.castSucc) *
        (cb.x ⟨k, hk⟩) ^ (e (Fin.last k)).val

lemma eval_mem {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a) :
    ∀ (k : ℕ) (hk : k ≤ a) (e : Fin k → Fin p), eval cb k hk e ∈ cb.H k
  | 0, _, _ => Subgroup.one_mem _
  | k + 1, hk, e => by
    simp only [eval]
    refine Subgroup.mul_mem _
      (cb.H_mono (Nat.le_succ k) hk (eval_mem cb k (Nat.le_of_succ_le hk) _)) ?_
    exact Subgroup.pow_mem _ (cb.mem_H_succ ⟨k, hk⟩) _

lemma eval_inj {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) :
    ∀ (k : ℕ) (hk : k ≤ a), Function.Injective (eval cb k hk)
  | 0, _, e₁, e₂, _ => funext fun i => Fin.elim0 i
  | k + 1, hk, e₁, e₂, heq => by
    simp only [eval] at heq
    letI : (cb.H k).Normal := cb.hH_norm k (Nat.le_of_succ_le hk)
    let π := QuotientGroup.mk' (cb.H k)
    have hπ1 : π (eval cb k (Nat.le_of_succ_le hk) (fun j => e₁ j.castSucc)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (eval_mem cb k (Nat.le_of_succ_le hk) _)
    have hπ2 : π (eval cb k (Nat.le_of_succ_le hk) (fun j => e₂ j.castSucc)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (eval_mem cb k (Nat.le_of_succ_le hk) _)
    have hq := congrArg π heq
    simp only [map_mul, hπ1, hπ2, one_mul, map_pow] at hq
    have hord : orderOf (π (cb.x ⟨k, hk⟩)) = p := by
      have hp1 : (π (cb.x ⟨k, hk⟩)) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (cb.hpow ⟨k, hk⟩)
      have hne1 : π (cb.x ⟨k, hk⟩) ≠ 1 := fun h =>
        cb.not_mem_H hp ⟨k, hk⟩ ((QuotientGroup.eq_one_iff _).mp h)
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp1) with h1 | hp'
      · exact False.elim (hne1 (orderOf_eq_one_iff.mp h1))
      · exact hp'
    have hlast : e₁ (Fin.last k) = e₂ (Fin.last k) := by
      have haux : ∀ u v : Fin p, u.val ≤ v.val →
          (π (cb.x ⟨k, hk⟩)) ^ u.val = (π (cb.x ⟨k, hk⟩)) ^ v.val → u = v := by
        intro u v huv he
        have hd : (π (cb.x ⟨k, hk⟩)) ^ (v.val - u.val) = 1 := by
          apply mul_right_cancel (b := (π (cb.x ⟨k, hk⟩)) ^ u.val)
          rw [← pow_add, Nat.sub_add_cancel huv, one_mul, he]
        have hdvd : p ∣ v.val - u.val := by
          have h := orderOf_dvd_of_pow_eq_one hd
          rwa [hord] at h
        have hlt : v.val - u.val < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt
        have hz : v.val - u.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      rcases le_total (e₁ (Fin.last k)).val (e₂ (Fin.last k)).val with hle | hle
      · exact haux _ _ hle hq
      · exact (haux _ _ hle hq.symm).symm
    rw [hlast] at heq
    have hinit := eval_inj hp cb k (Nat.le_of_succ_le hk) (mul_right_cancel heq)
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hinit j) i

noncomputable def evalEquiv {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (k : ℕ) (hk : k ≤ a) : (Fin k → Fin p) ≃ cb.H k := by
  classical
  let f : (Fin k → Fin p) → cb.H k := fun e => ⟨eval cb k hk e, eval_mem cb k hk e⟩
  have hinj : Function.Injective f := fun e₁ e₂ h =>
    eval_inj hp cb k hk (congrArg Subtype.val h)
  letI : Fintype (cb.H k) := Fintype.ofFinite _
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, cb.hH_card k hk]
  exact Equiv.ofBijective f hbij

def padVec {p : ℕ} [NeZero p] {j k : ℕ} (hjk : j ≤ k) (e : Fin j → Fin p) : Fin k → Fin p :=
  fun i => if h : i.val < j then e ⟨i.val, h⟩ else 0

lemma eval_padVec {G : Type} [Group G] {p a : ℕ} [NeZero p] (cb : CentralBasis G p a) :
    ∀ {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ a) (e : Fin j → Fin p),
      eval cb k hk (padVec hjk e) = eval cb j (hjk.trans hk) e
  | j, 0, hjk, hk, e => by
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | j, k + 1, hjk, hk, e => by
    by_cases hjk' : j ≤ k
    · simp only [eval]
      have hlast : padVec hjk e (Fin.last k) = 0 := by
        dsimp [padVec]; rw [dif_neg (by simp; omega)]
      have hcast : (fun i : Fin k => padVec hjk e i.castSucc) = padVec hjk' e := by
        funext i; rfl
      rw [hlast, hcast, Fin.val_zero, pow_zero, mul_one]
      exact eval_padVec cb hjk' (Nat.le_of_succ_le hk) e
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      have hpad : padVec hjk e = e := by
        funext i; dsimp [padVec]; rw [if_pos i.isLt]
      rw [hpad]

def basisVec {p : ℕ} (hp : 1 < p) {k : ℕ} (i : Fin k) : Fin k → Fin p :=
  fun j => if j = i then ⟨1, hp⟩ else ⟨0, by omega⟩

lemma eval_basisVec {G : Type} [Group G] {p a : ℕ} (hp : 1 < p) (cb : CentralBasis G p a) :
    ∀ {k : ℕ} (hk : k ≤ a) (i : Fin k),
      eval cb k hk (basisVec hp i) = cb.x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
    refine Fin.lastCases ?_ ?_ i
    · dsimp only [eval, basisVec]
      rw [if_pos rfl, pow_one]
      have hzero : ∀ (m : ℕ) (hm : m ≤ a), eval cb m hm (fun _ => ⟨0, by omega⟩) = 1 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          dsimp only [eval]
          rw [pow_zero, mul_one]
          exact ih (Nat.le_of_succ_le hm)
      have hcast : (fun j : Fin k => if j.castSucc = Fin.last k then (⟨1, hp⟩ : Fin p) else ⟨0, by omega⟩) =
          fun _ => ⟨0, by omega⟩ := by
        funext j; rw [if_neg (Fin.castSucc_ne_last j)]
      rw [hcast, hzero k (Nat.le_of_succ_le hk), one_mul]
      rfl
    · intro j
      dsimp only [eval]
      have hlast : basisVec hp j.castSucc (Fin.last k) = ⟨0, by omega⟩ := by
        dsimp [basisVec]; rw [if_neg (Fin.castSucc_ne_last j).symm]
      have hcast : (fun l : Fin k => basisVec hp j.castSucc l.castSucc) = basisVec hp j := by
        funext l; simp [basisVec, Fin.castSucc_inj]
      rw [hlast, hcast]
      dsimp only
      rw [pow_zero, mul_one]
      exact eval_basisVec hp cb (Nat.le_of_succ_le hk) j

/-- Power-commutator code type for a `p`-group of order `p ^ a`. -/
abbrev PCode (p a : ℕ) :=
  ((k : Fin a) → (Fin k.val → Fin p)) ×
  ((k : Fin a) → (j : Fin k.val) → (Fin j.val → Fin p))

noncomputable def pcode {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) : PCode p a :=
  (fun k => (evalEquiv hp cb k.val (Nat.le_of_lt k.isLt)).symm ⟨(cb.x k) ^ p, cb.hpow k⟩,
   fun k j => (evalEquiv hp cb j.val (Nat.le_of_lt (j.isLt.trans k.isLt))).symm
     ⟨cb.x k * cb.x ⟨j.val, j.isLt.trans k.isLt⟩ * (cb.x k)⁻¹ *
        (cb.x ⟨j.val, j.isLt.trans k.isLt⟩)⁻¹,
      cb.hcomm ⟨j.val, j.isLt.trans k.isLt⟩ (cb.x k)⟩)

lemma eval_pcode_pow {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (k : Fin a) :
    eval cb k.val (Nat.le_of_lt k.isLt) ((pcode hp cb).1 k) = (cb.x k) ^ p := by
  have h := (evalEquiv hp cb k.val (Nat.le_of_lt k.isLt)).apply_symm_apply
    ⟨(cb.x k) ^ p, cb.hpow k⟩
  exact congrArg Subtype.val h

lemma eval_pcode_comm {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (k : Fin a) (j : Fin k.val) :
    eval cb j.val (Nat.le_of_lt (j.isLt.trans k.isLt)) ((pcode hp cb).2 k j) =
      cb.x k * cb.x ⟨j.val, j.isLt.trans k.isLt⟩ * (cb.x k)⁻¹ *
        (cb.x ⟨j.val, j.isLt.trans k.isLt⟩)⁻¹ := by
  have h := (evalEquiv hp cb j.val (Nat.le_of_lt (j.isLt.trans k.isLt))).apply_symm_apply
    ⟨cb.x k * cb.x ⟨j.val, j.isLt.trans k.isLt⟩ * (cb.x k)⁻¹ *
       (cb.x ⟨j.val, j.isLt.trans k.isLt⟩)⁻¹,
     cb.hcomm ⟨j.val, j.isLt.trans k.isLt⟩ (cb.x k)⟩
  exact congrArg Subtype.val h

lemma mulEquiv_H_of_same_pcode {G₁ G₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    {p a : ℕ} (hp : p.Prime)
    (cb₁ : CentralBasis G₁ p a) (cb₂ : CentralBasis G₂ p a)
    (hcode : pcode hp cb₁ = pcode hp cb₂) :
    ∀ (k : ℕ) (hk : k ≤ a),
      ∀ u v : cb₁.H k,
        ((evalEquiv hp cb₁ k hk).symm.trans (evalEquiv hp cb₂ k hk)) (u * v) =
          ((evalEquiv hp cb₁ k hk).symm.trans (evalEquiv hp cb₂ k hk)) u *
            ((evalEquiv hp cb₁ k hk).symm.trans (evalEquiv hp cb₂ k hk)) v := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro k
  induction k with
  | zero =>
    intro hk u v
    have hbot : ∀ {G : Type} [Group G] (K : Subgroup G), K = ⊥ → ∀ w : K, w = 1 := by
      intro G _ K hK w
      apply Subtype.ext
      subst hK
      exact Subgroup.mem_bot.mp w.2
    have h1 : ∀ w : cb₂.H 0, w = 1 := hbot (cb₂.H 0) cb₂.H_zero
    let Φ := (evalEquiv hp cb₁ 0 hk).symm.trans (evalEquiv hp cb₂ 0 hk)
    change Φ (u * v) = Φ u * Φ v
    rw [h1 (Φ (u * v)), h1 (Φ u), h1 (Φ v), mul_one]
  | succ k ih =>
    intro hk
    have hk' : k ≤ a := Nat.le_of_succ_le hk
    let f : cb₁.H k ≃* cb₂.H k :=
      { toEquiv := (evalEquiv hp cb₁ k hk').symm.trans (evalEquiv hp cb₂ k hk')
        map_mul' := ih hk' }
    have hf_eval (e : Fin k → Fin p) :
        (f ⟨eval cb₁ k hk' e, eval_mem cb₁ k hk' e⟩ : G₂) = eval cb₂ k hk' e := by
      change ((evalEquiv hp cb₂ k hk') ((evalEquiv hp cb₁ k hk').symm
        ((evalEquiv hp cb₁ k hk') e)) : G₂) = eval cb₂ k hk' e
      rw [Equiv.symm_apply_apply]; rfl
    have hf_sub {j : ℕ} (hjk : j ≤ k) (e : Fin j → Fin p) :
        (f ⟨eval cb₁ j (hjk.trans hk') e, cb₁.H_mono hjk hk' (eval_mem cb₁ j (hjk.trans hk') e)⟩ : G₂) =
          eval cb₂ j (hjk.trans hk') e := by
      have h1 : (⟨eval cb₁ j (hjk.trans hk') e, cb₁.H_mono hjk hk' (eval_mem cb₁ j (hjk.trans hk') e)⟩ : cb₁.H k) =
          ⟨eval cb₁ k hk' (padVec hjk e), eval_mem cb₁ k hk' (padVec hjk e)⟩ :=
        Subtype.ext (eval_padVec cb₁ hjk hk' e).symm
      rw [h1, hf_eval, eval_padVec cb₂ hjk hk' e]
    let x₁ := cb₁.x ⟨k, hk⟩
    let x₂ := cb₂.x ⟨k, hk⟩
    have hf_pow : (f ⟨x₁ ^ p, cb₁.hpow ⟨k, hk⟩⟩ : G₂) = x₂ ^ p := by
      have h1 : (⟨x₁ ^ p, cb₁.hpow ⟨k, hk⟩⟩ : cb₁.H k) =
          ⟨eval cb₁ k hk' ((pcode hp cb₁).1 ⟨k, hk⟩), eval_mem cb₁ k hk' _⟩ :=
        Subtype.ext (eval_pcode_pow hp cb₁ ⟨k, hk⟩).symm
      rw [h1, hf_eval, hcode, eval_pcode_pow hp cb₂ ⟨k, hk⟩]
    letI : (cb₁.H k).Normal := cb₁.hH_norm k hk'
    letI : (cb₂.H k).Normal := cb₂.hH_norm k hk'
    have hf_conj : ∀ h : cb₁.H k,
        (f ⟨x₁ * (h : G₁) * x₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 x₁⟩ : G₂) =
          x₂ * (f h : G₂) * x₂⁻¹ := by
      let c₁ : cb₁.H k →* cb₁.H k :=
        { toFun := fun h => ⟨x₁ * (h : G₁) * x₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 x₁⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      let c₂ : cb₂.H k →* cb₂.H k :=
        { toFun := fun h => ⟨x₂ * (h : G₂) * x₂⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 x₂⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      suffices hhom : f.toMonoidHom.comp c₁ = c₂.comp f.toMonoidHom by
        intro h
        exact congrArg Subtype.val (DFunLike.congr_fun hhom h)
      have hgen : Subgroup.closure {u : cb₁.H k | ∃ j : Fin k, cb₁.x ⟨j.val, j.isLt.trans hk⟩ = u.val} = ⊤ := by
        apply top_unique
        intro u _
        have hu : (u : G₁) ∈ Subgroup.closure {g : G₁ | ∃ i : Fin a, i.val < k ∧ cb₁.x i = g} := by
          rw [← cb₁.hH_eq k hk']; exact u.2
        refine Subgroup.closure_induction (p := fun g hg =>
          (⟨g, by rw [cb₁.hH_eq k hk']; exact hg⟩ : cb₁.H k) ∈
            Subgroup.closure {u : cb₁.H k | ∃ j : Fin k, cb₁.x ⟨j.val, j.isLt.trans hk⟩ = u.val})
          ?_ ?_ ?_ ?_ hu
        · rintro g ⟨i, hi, rfl⟩
          exact Subgroup.subset_closure ⟨⟨i.val, hi⟩, rfl⟩
        · exact Subgroup.one_mem _
        · intro a b ha hb iha ihb
          exact Subgroup.mul_mem _ iha ihb
        · intro a ha iha
          exact Subgroup.inv_mem _ iha
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro u ⟨j, hj⟩
      apply Subtype.ext
      let j_a : Fin a := ⟨j.val, j.isLt.trans hk⟩
      have hu_eq : u = ⟨eval cb₁ k hk' (basisVec hp.one_lt j), eval_mem cb₁ k hk' _⟩ := by
        apply Subtype.ext
        change (u : G₁) = eval cb₁ k hk' (basisVec hp.one_lt j)
        rw [eval_basisVec hp.one_lt cb₁ hk' j]
        exact hj.symm
      have hfu : (f u : G₂) = cb₂.x j_a := by
        rw [hu_eq, hf_eval, eval_basisVec hp.one_lt cb₂ hk' j]
      let w₁ : cb₁.H k := ⟨eval cb₁ j.val (Nat.le_of_lt (j.isLt.trans hk)) ((pcode hp cb₁).2 ⟨k, hk⟩ j),
        cb₁.H_mono (Nat.le_of_lt j.isLt) hk' (eval_mem cb₁ j.val _ _)⟩
      have hc₁u : c₁ u = w₁ * u := by
        apply Subtype.ext
        change x₁ * (u : G₁) * x₁⁻¹ = eval cb₁ j.val _ ((pcode hp cb₁).2 ⟨k, hk⟩ j) * (u : G₁)
        dsimp only [x₁]
        rw [eval_pcode_comm hp cb₁ ⟨k, hk⟩ j, ← hj]
        group
      have hfw : (f w₁ : G₂) = x₂ * cb₂.x j_a * x₂⁻¹ * (cb₂.x j_a)⁻¹ := by
        calc (f w₁ : G₂)
            = eval cb₂ j.val (Nat.le_of_lt (j.isLt.trans hk)) ((pcode hp cb₁).2 ⟨k, hk⟩ j) :=
              hf_sub (Nat.le_of_lt j.isLt) ((pcode hp cb₁).2 ⟨k, hk⟩ j)
          _ = eval cb₂ j.val (Nat.le_of_lt (j.isLt.trans hk)) ((pcode hp cb₂).2 ⟨k, hk⟩ j) := by
              rw [hcode]
          _ = x₂ * cb₂.x j_a * x₂⁻¹ * (cb₂.x j_a)⁻¹ :=
              eval_pcode_comm hp cb₂ ⟨k, hk⟩ j
      change (f (c₁ u) : G₂) = x₂ * (f u : G₂) * x₂⁻¹
      rw [hc₁u, map_mul, Subgroup.coe_mul, hfw, hfu]
      group
    have hf_conj_pow : ∀ (r : ℕ) (h : cb₁.H k),
        (f ⟨x₁ ^ r * (h : G₁) * (x₁ ^ r)⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 (x₁ ^ r)⟩ : G₂) =
          x₂ ^ r * (f h : G₂) * (x₂ ^ r)⁻¹ := by
      intro r
      induction r with
      | zero => intro h; simp
      | succ r ihr =>
        intro h
        let hr : cb₁.H k := ⟨x₁ ^ r * (h : G₁) * (x₁ ^ r)⁻¹,
          Subgroup.Normal.conj_mem inferInstance _ h.2 (x₁ ^ r)⟩
        have hstep : (⟨x₁ ^ (r + 1) * (h : G₁) * (x₁ ^ (r + 1))⁻¹,
            Subgroup.Normal.conj_mem inferInstance _ h.2 (x₁ ^ (r + 1))⟩ : cb₁.H k) =
            ⟨x₁ * (hr : G₁) * x₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ hr.2 x₁⟩ := by
          apply Subtype.ext
          change x₁ ^ (r + 1) * (h : G₁) * (x₁ ^ (r + 1))⁻¹ =
            x₁ * (x₁ ^ r * (h : G₁) * (x₁ ^ r)⁻¹) * x₁⁻¹
          rw [pow_succ']
          group
        rw [hstep, hf_conj hr, ihr h, pow_succ']
        group
    let Φ := (evalEquiv hp cb₁ (k + 1) hk).symm.trans (evalEquiv hp cb₂ (k + 1) hk)
    have hΦ_mk (h : cb₁.H k) (r : Fin p) :
        (Φ ⟨(h : G₁) * x₁ ^ r.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : G₂) =
        (f h : G₂) * x₂ ^ r.val := by
      obtain ⟨e, he⟩ := (evalEquiv hp cb₁ k hk').surjective h
      let e' : Fin (k + 1) → Fin p := Fin.snoc e r
      have he'_val : eval cb₁ (k + 1) hk e' = (h : G₁) * x₁ ^ r.val := by
        simp only [eval, e', Fin.snoc_castSucc, Fin.snoc_last]
        rw [show eval cb₁ k hk' e = (h : G₁) from congrArg Subtype.val he]
      have harg : (⟨(h : G₁) * x₁ ^ r.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : cb₁.H (k + 1)) =
          evalEquiv hp cb₁ (k + 1) hk e' := Subtype.ext he'_val.symm
      rw [harg]
      change ((evalEquiv hp cb₂ (k + 1) hk) ((evalEquiv hp cb₁ (k + 1) hk).symm
        ((evalEquiv hp cb₁ (k + 1) hk) e')) : G₂) = _
      rw [Equiv.symm_apply_apply]
      change eval cb₂ (k + 1) hk e' = (f h : G₂) * x₂ ^ r.val
      simp only [eval, e', Fin.snoc_castSucc, Fin.snoc_last]
      have hh : h = ⟨eval cb₁ k hk' e, eval_mem cb₁ k hk' e⟩ :=
        Subtype.ext (congrArg Subtype.val he).symm
      rw [hh, hf_eval]
    intro u v
    obtain ⟨eu, rfl⟩ := (evalEquiv hp cb₁ (k + 1) hk).surjective u
    obtain ⟨ev, rfl⟩ := (evalEquiv hp cb₁ (k + 1) hk).surjective v
    let h₁ : cb₁.H k := ⟨eval cb₁ k hk' (fun j => eu j.castSucc), eval_mem cb₁ k hk' _⟩
    let h₂ : cb₁.H k := ⟨eval cb₁ k hk' (fun j => ev j.castSucc), eval_mem cb₁ k hk' _⟩
    let r₁ : Fin p := eu (Fin.last k)
    let r₂ : Fin p := ev (Fin.last k)
    have hu_eq : evalEquiv hp cb₁ (k + 1) hk eu =
        ⟨(h₁ : G₁) * x₁ ^ r₁.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₁.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := Subtype.ext rfl
    have hv_eq : evalEquiv hp cb₁ (k + 1) hk ev =
        ⟨(h₂ : G₁) * x₁ ^ r₂.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₂.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := Subtype.ext rfl
    apply Subtype.ext
    rw [hu_eq, hv_eq, Subgroup.coe_mul, hΦ_mk h₁ r₁, hΦ_mk h₂ r₂]
    let h₂' : cb₁.H k := ⟨x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹,
      Subgroup.Normal.conj_mem inferInstance _ h₂.2 (x₁ ^ r₁.val)⟩
    by_cases hsum : r₁.val + r₂.val < p
    · let r₃ : Fin p := ⟨r₁.val + r₂.val, hsum⟩
      have hprod : (⟨(h₁ : G₁) * x₁ ^ r₁.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₁.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : cb₁.H (k + 1)) *
          ⟨(h₂ : G₁) * x₁ ^ r₂.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₂.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ =
          ⟨((h₁ * h₂' : cb₁.H k) : G₁) * x₁ ^ r₃.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk (h₁ * h₂').2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := by
        apply Subtype.ext
        change ((h₁ : G₁) * x₁ ^ r₁.val) * ((h₂ : G₁) * x₁ ^ r₂.val) =
          ((h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹)) * x₁ ^ (r₁.val + r₂.val)
        rw [pow_add]; group
      rw [hprod, hΦ_mk (h₁ * h₂') r₃, map_mul, Subgroup.coe_mul, hf_conj_pow r₁.val h₂]
      change ((f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹)) * x₂ ^ (r₁.val + r₂.val) =
        ((f h₁ : G₂) * x₂ ^ r₁.val) * ((f h₂ : G₂) * x₂ ^ r₂.val)
      rw [pow_add]; group
    · have hge : p ≤ r₁.val + r₂.val := by omega
      have hrem_lt : r₁.val + r₂.val - p < p := by have := r₁.isLt; have := r₂.isLt; omega
      let r₃ : Fin p := ⟨r₁.val + r₂.val - p, hrem_lt⟩
      let xp₁ : cb₁.H k := ⟨x₁ ^ p, cb₁.hpow ⟨k, hk⟩⟩
      have hprod : (⟨(h₁ : G₁) * x₁ ^ r₁.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₁.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : cb₁.H (k + 1)) *
          ⟨(h₂ : G₁) * x₁ ^ r₂.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₂.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ =
          ⟨((h₁ * h₂' * xp₁ : cb₁.H k) : G₁) * x₁ ^ r₃.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk (h₁ * h₂' * xp₁).2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := by
        apply Subtype.ext
        change ((h₁ : G₁) * x₁ ^ r₁.val) * ((h₂ : G₁) * x₁ ^ r₂.val) =
          ((h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹) * x₁ ^ p) *
            x₁ ^ (r₁.val + r₂.val - p)
        have hsplit : p + (r₁.val + r₂.val - p) = r₁.val + r₂.val := by omega
        calc ((h₁ : G₁) * x₁ ^ r₁.val) * ((h₂ : G₁) * x₁ ^ r₂.val)
            = (h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹) *
                (x₁ ^ r₁.val * x₁ ^ r₂.val) := by group
          _ = (h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹) *
                (x₁ ^ p * x₁ ^ (r₁.val + r₂.val - p)) := by rw [← pow_add, ← pow_add, hsplit]
          _ = _ := by group
      rw [hprod, hΦ_mk (h₁ * h₂' * xp₁) r₃, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
        hf_conj_pow r₁.val h₂, hf_pow]
      change ((f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) * x₂ ^ p) *
          x₂ ^ (r₁.val + r₂.val - p) =
        ((f h₁ : G₂) * x₂ ^ r₁.val) * ((f h₂ : G₂) * x₂ ^ r₂.val)
      have hsplit : p + (r₁.val + r₂.val - p) = r₁.val + r₂.val := by omega
      calc ((f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) * x₂ ^ p) *
            x₂ ^ (r₁.val + r₂.val - p)
          = (f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) *
              (x₂ ^ p * x₂ ^ (r₁.val + r₂.val - p)) := by group
        _ = (f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) *
              (x₂ ^ r₁.val * x₂ ^ r₂.val) := by rw [← pow_add, hsplit, pow_add]
        _ = _ := by group

lemma six_mul_pcode_exp (a : ℕ) :
    6 * (∑ k ∈ Finset.range a, (k + ∑ j ∈ Finset.range k, j)) = a ^ 3 - a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hsum : 2 * ∑ j ∈ Finset.range a, j = a * (a - 1) := by
      have h := Finset.sum_range_id_mul_two a
      omega
    have h1 : a ≤ a ^ 3 := by
      cases a with
      | zero => simp
      | succ n =>
        have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        omega
    have h2 : a + 1 ≤ (a + 1) ^ 3 := by
      have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
      omega
    have h3 : 6 * (a + ∑ j ∈ Finset.range a, j) = 3 * a ^ 2 + 3 * a := by
      cases a with
      | zero => simp
      | succ n =>
        have hsum' : 2 * ∑ j ∈ Finset.range (n + 1), j = (n + 1) * n := by
          simpa using hsum
        nlinarith
    zify [h1, h2]
    have h3z : (6 * (a + ∑ j ∈ Finset.range a, j) : ℤ) = 3 * (a : ℤ) ^ 2 + 3 * (a : ℤ) := by
      exact_mod_cast h3
    linarith [h3z, show ((a + 1 : ℕ) : ℤ) ^ 3 - ((a + 1 : ℕ) : ℤ) =
      ((a : ℤ) ^ 3 - (a : ℤ)) + (3 * (a : ℤ) ^ 2 + 3 * (a : ℤ)) by push_cast; ring]

lemma card_pcode (p a : ℕ) :
    Nat.card (PCode p a) = p ^ ((a ^ 3 - a) / 6) := by
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi]
  have h1 : (∏ k : Fin a, Nat.card (Fin k.val → Fin p)) = ∏ k : Fin a, p ^ k.val :=
    Finset.prod_congr rfl fun k _ => by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  have h2 : (∏ k : Fin a, Nat.card ((j : Fin k.val) → Fin j.val → Fin p)) =
      ∏ k : Fin a, ∏ j : Fin k.val, p ^ j.val :=
    Finset.prod_congr rfl fun k _ => by
      rw [Nat.card_pi]
      exact Finset.prod_congr rfl fun j _ => by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  have hterm : ∀ k : Fin a, p ^ k.val * (∏ j : Fin k.val, p ^ j.val) =
      p ^ (k.val + ∑ j ∈ Finset.range k.val, j) := by
    intro k
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => j) k.val
  rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => k + ∑ j ∈ Finset.range k, j) a]
  congr 1
  have h6 := six_mul_pcode_exp a
  omega

lemma g_prime_pow_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    g (p ^ a) ≤ p ^ ((a ^ 3 - a) / 6) := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p ^ a}
  have hfinS : Finite S := (classes_finite (p ^ a)).to_subtype
  let cb (x : S) : CentralBasis (Quotient.out x.1 : FiniteGrp.{0}) p a :=
    (exists_centralBasis hp a (↥(Quotient.out x.1 : FiniteGrp.{0})) (card_out x.2)).some
  let enc (x : S) : PCode p a := pcode hp (cb x)
  have hinj : Function.Injective enc := by
    intro x y hxy
    have hmul := mulEquiv_H_of_same_pcode hp (cb x) (cb y) hxy a le_rfl
    let eH : (cb x).H a ≃* (cb y).H a :=
      { toEquiv := (evalEquiv hp (cb x) a le_rfl).symm.trans (evalEquiv hp (cb y) a le_rfl)
        map_mul' := hmul }
    have htop_x : (cb x).H a = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((cb x).hH_card a le_rfl |>.trans (card_out x.2).symm)
    have htop_y : (cb y).H a = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((cb y).hH_card a le_rfl |>.trans (card_out y.2).symm)
    let ex : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (cb x).H a :=
      Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop_x.symm)
    let ey : (cb y).H a ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      (MulEquiv.subgroupCongr htop_y).trans Subgroup.topEquiv
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv ((ex.trans eH).trans ey))
      _ = y.1 := Quotient.out_eq _
  change S.ncard ≤ _
  rw [← Nat.card_coe_set_eq, ← card_pcode p a]
  exact Nat.card_le_card_of_injective enc hinj

lemma card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ g n * Nat.card C := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let : Finite S := (classes_finite n).to_subtype
  let cls (a : A) : S := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let representative (c : Set.range cls) : A := c.property.choose
  let mark (c : Set.range cls) (a : A) (h : cls a = c.val) : C :=
    code a (representative c) (((inducedFunctor FiniteGrp.toGrp).mapIso
      (Classical.choice (Quotient.exact (congrArg Subtype.val
        (h.trans c.property.choose_spec.symm))))).groupIsoToMulEquiv)
  let encode (a : A) : S × C := (cls a, mark ⟨cls a, a, rfl⟩ a rfl)
  have injective : Function.Injective encode := by
    intro a b h
    have hc : cls a = cls b := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls b, b, rfl⟩ b rfl at hm
    have hr : (⟨cls a, a, rfl⟩ : Set.range cls) = ⟨cls b, b, rfl⟩ := Subtype.ext hc
    have hm' : mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls a, a, rfl⟩ b hc.symm := by
      have step (c : Set.range cls) (he : (⟨cls a, a, rfl⟩ : Set.range cls) = c)
          (hb : cls b = c.val) : mark ⟨cls a, a, rfl⟩ b hc.symm = mark c b hb := by
        subst c; rfl
      exact hm.trans (step _ hr rfl).symm
    exact sep _ _ _ _ _ hm'
  change Nat.card A ≤ S.ncard * Nat.card C
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

lemma triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

set_option maxHeartbeats 800000 in
lemma sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤ g (2 ^ (d + s)) * 2 ^ (d * d) := by
  let Slot := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
  let Param := Slot → (Fin s → ZMod 2)
  let basis {k : ℕ} (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1
  let entry (t : Param) (i j : Fin d) : Fin s → ZMod 2 :=
    if h : j < i then t (.inl ⟨i, ⟨j.val, h⟩⟩)
    else if i = j then
      if hl : i.val < s then basis ⟨i.val, hl⟩
      else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
    else 0
  let form (t : Param) (a b : Fin d → ZMod 2) : Fin s → ZMod 2 :=
    fun k => ∑ i, ∑ j, a i * b j * entry t i j k
  have form_zero_left (t : Param) (b : Fin d → ZMod 2) : form t 0 b = 0 := by
    funext k; simp [form]
  have form_zero_right (t : Param) (a : Fin d → ZMod 2) : form t a 0 = 0 := by
    funext k; simp [form]
  have form_add_left (t : Param) (a₁ a₂ b : Fin d → ZMod 2) :
      form t (a₁ + a₂) b = form t a₁ b + form t a₂ b := by
    funext k; simp [form, add_mul, Finset.sum_add_distrib]
  have form_add_right (t : Param) (a b₁ b₂ : Fin d → ZMod 2) :
      form t a (b₁ + b₂) = form t a b₁ + form t a b₂ := by
    funext k; simp [form, mul_add, add_mul, Finset.sum_add_distrib]
  have form_neg_left (t : Param) (a b : Fin d → ZMod 2) : form t (-a) b = -form t a b := by
    funext k; simp [form]
  have form_neg_right (t : Param) (a b : Fin d → ZMod 2) : form t a (-b) = -form t a b := by
    funext k; simp [form]
  have double_zero {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
    funext j; exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)
  let Carrier := PProd (Fin d → ZMod 2) (Fin s → ZMod 2)
  have pprod_ext {x y : Carrier} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
    cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
  let equivProd : Carrier ≃ (Fin d → ZMod 2) × (Fin s → ZMod 2) :=
    { toFun := fun x => (x.1, x.2)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hfin : Finite Carrier := Finite.of_equiv _ equivProd.symm
  let grp (t : Param) : Group Carrier :=
    letI : Mul Carrier := ⟨fun x y => ⟨x.1 + y.1, x.2 + y.2 + form t x.1 y.1⟩⟩
    letI : One Carrier := ⟨⟨0, 0⟩⟩
    letI : Inv Carrier := ⟨fun x => ⟨-x.1, -x.2 + form t x.1 x.1⟩⟩
    { mul_assoc := fun x y z => pprod_ext
        (by change (x.1 + y.1) + z.1 = x.1 + (y.1 + z.1); abel)
        (by change (x.2 + y.2 + form t x.1 y.1) + z.2 + form t (x.1 + y.1) z.1 =
              x.2 + (y.2 + z.2 + form t y.1 z.1) + form t x.1 (y.1 + z.1)
            rw [form_add_left, form_add_right]; abel)
      one_mul := fun x => pprod_ext
        (by change 0 + x.1 = x.1; simp)
        (by change 0 + x.2 + form t 0 x.1 = x.2; simp [form_zero_left])
      mul_one := fun x => pprod_ext
        (by change x.1 + 0 = x.1; simp)
        (by change x.2 + 0 + form t x.1 0 = x.2; simp [form_zero_right])
      inv_mul_cancel := fun x => pprod_ext
        (by change -x.1 + x.1 = 0; abel)
        (by change (-x.2 + form t x.1 x.1) + x.2 + form t (-x.1) x.1 = 0
            rw [form_neg_left]; abel) }
  let bundled (t : Param) : FiniteGrp.{0} :=
    @FiniteGrp.of Carrier (grp t) hfin
  have hord (t : Param) : Nat.card (bundled t) = 2 ^ (d + s) := by
    change Nat.card Carrier = 2 ^ (d + s)
    rw [Nat.card_congr equivProd]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
  have eval_basis (t : Param) (i j : Fin d) : form t (basis i) (basis j) = entry t i j := by
    funext k
    change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
    simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
  have entry_fixed (t : Param) (i : Fin s) :
      entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
    simp [entry, i.isLt]
  have entry_upper (t : Param) {i j : Fin d} (h : i < j) : entry t i j = 0 := by
    simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]
  have entry_inj {t u : Param} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
    funext k
    rcases k with ⟨i, j⟩ | k
    · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
      have hj : j' < i := j.isLt
      simpa [entry, hj, j'] using h i j'
    · have hk : s + k.val < d := by have := k.isLt; omega
      let i : Fin d := ⟨s + k.val, hk⟩
      have hi : ¬ i.val < s := by simp [i]
      simpa [entry, hi, i] using h i i
  have comm_eq (t : Param) (x y : bundled t) :
      (⁅x, y⁆ : bundled t) = (⟨0, form t x.1 y.1 - form t y.1 x.1⟩ : Carrier) := by
    rw [commutatorElement_def]
    apply pprod_ext
    · change ((x.1 + y.1) + -x.1) + -y.1 = 0; abel
    · change (((x.2 + y.2 + form t x.1 y.1) + (-x.2 + form t x.1 x.1) + form t (x.1 + y.1) (-x.1))
        + (-y.2 + form t y.1 y.1) + form t ((x.1 + y.1) + -x.1) (-y.1)) =
        form t x.1 y.1 - form t y.1 x.1
      rw [form_add_left, form_neg_right, form_neg_right,
          show (x.1 + y.1) + -x.1 = y.1 by abel, form_neg_right]
      abel
  have sq_eq_of_base (t : Param) {a b : bundled t} (hab : a.1 = b.1) : a * a = b * b := by
    apply pprod_ext
    · change a.1 + a.1 = b.1 + b.1; rw [hab]
    · change a.2 + a.2 + form t a.1 a.1 = b.2 + b.2 + form t b.1 b.1
      rw [double_zero, double_zero, zero_add, zero_add, hab]
  let gen (t : Param) (i : Fin d) : bundled t := ⟨basis i, 0⟩
  let Z (t : Param) (z : Fin s → ZMod 2) : bundled t := ⟨0, z⟩
  have gen_sq (t : Param) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
    apply pprod_ext
    · exact double_zero (basis i)
    · change 0 + 0 + form t (basis i) (basis i) = entry t i i
      rw [zero_add, zero_add, eval_basis]
  have gen_comm (t : Param) (i j : Fin d) (h : j < i) :
      ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
    rw [comm_eq]
    apply pprod_ext
    · rfl
    · change form t (basis i) (basis j) - form t (basis j) (basis i) = entry t i j
      rw [eval_basis, eval_basis, entry_upper t h, sub_zero]
  have Z_add (t : Param) (u v : Fin s → ZMod 2) : Z t (u + v) = Z t u * Z t v := by
    apply pprod_ext
    · change 0 = (0 : Fin d → ZMod 2) + 0; simp
    · change u + v = u + v + form t 0 0; rw [form_zero_left, add_zero]
  let code (a r : Param) (e : bundled a ≃* bundled r) (i : Fin d) : Fin d → ZMod 2 :=
    (e (gen a i)).1
  have sep (a b r : Param) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b := by
    have hb : ∀ i : Fin d, (e (gen a i)).1 = (f (gen b i)).1 := congrFun h
    have hsquare (i : Fin d) : e (Z a (entry a i i)) = f (Z b (entry b i i)) := by
      rw [← gen_sq, ← gen_sq, map_mul, map_mul]
      exact sq_eq_of_base r (hb i)
    have hfix (i : Fin s) : e (Z a (basis i)) = f (Z b (basis i)) := by
      simpa only [entry_fixed a i, entry_fixed b i] using hsquare (Fin.castLE hs i)
    have hagree (w : Fin s → ZMod 2) : e (Z a w) = f (Z b w) := by
      have hz : e (Z a 0) = f (Z b 0) := e.map_one.trans f.map_one.symm
      induction w using Pi.single_induction with
      | zero => exact hz
      | add u v hu hv =>
        calc e (Z a (u + v)) = e (Z a u * Z a v) := congrArg e (Z_add a u v)
          _ = e (Z a u) * e (Z a v) := map_mul e _ _
          _ = f (Z b u) * f (Z b v) := by rw [hu, hv]
          _ = f (Z b u * Z b v) := (map_mul f _ _).symm
          _ = f (Z b (u + v)) := congrArg f (Z_add b u v).symm
      | single i x =>
        have bit : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
        rcases bit x with rfl | rfl
        · simpa only [Pi.single_zero] using hz
        · exact hfix i
    have recover {v w : Fin s → ZMod 2} (hv : e (Z a v) = f (Z b w)) : v = w :=
      congrArg PProd.snd (f.injective ((hagree v).symm.trans hv))
    apply entry_inj
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [entry_upper a hij, entry_upper b hij]
    · exact recover (hsquare i)
    · apply recover
      rw [← gen_comm a i j hji, ← gen_comm b i j hji, map_commutatorElement, map_commutatorElement,
          comm_eq, comm_eq, hb i, hb j]
  have hcount := card_le_of_relative_codes bundled hord code sep
  have hparam : Nat.card Param = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
    change Nat.card (Slot → Fin s → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
    dsimp only [Slot]
    rw [Nat.card_sum, triangular_card, Nat.card_fin]
    congr 2; omega
  rw [hparam] at hcount
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at hcount
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using hcount

lemma higman_converted (m d s : ℕ) (hs : s ≤ d) (horder : d + s = m)
    (hexp : 2 * m ^ 3 + (d * d) * 27 ≤ (s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((d * d) * 27)) _ (Nat.pow_pos (by decide))
  calc
    2 ^ (2 * m ^ 3) * 2 ^ ((d * d) * 27) = 2 ^ (2 * m ^ 3 + (d * d) * 27) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (g (2 ^ m) ^ 27 * 2 ^ ((d * d) * 27)) * 2 ^ (12 * m ^ 2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

lemma higman_lower :
    ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  intro m hm
  let k := m / 3 - 1
  have cases_m : m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 := by
    dsimp [k]; omega
  have teven (u : ℕ) : (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have todd (u : ℕ) : (2 * u + 1) * (2 * u + 1 - 1) / 2 = (2 * u + 1) * u := by
    rw [show 2 * u + 1 - 1 = 2 * u by omega,
        show (2 * u + 1) * (2 * u) = (2 * u + 1) * u * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
  have even_pred : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rcases cases_m with h | h | h
  · apply higman_converted m (2 * (k + 1)) (k + 1) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 1) =
          (k + 1) * (2 * k + 1) + (k + 1) by omega]
    exact le_of_eq (by ring)
  · apply higman_converted m (2 * (k + 1)) (k + 2) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 2) =
          (k + 1) * (2 * k + 1) + k by omega]
    exact Nat.le.intro (k := 27 * k + 10) (by ring)
  · apply higman_converted m (2 * (k + 1) + 1) (k + 2) (by omega) (by omega)
    rw [h, todd,
        show (2 * (k + 1) + 1) * (k + 1) + (2 * (k + 1) + 1) - (k + 2) =
          (2 * (k + 1) + 1) * (k + 1) + (k + 1) by omega]
    exact Nat.le.intro (k := 18 * k + 23) (by ring)

end Erdos1160.R2H2R2H3R1H1H2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H1_R1.H2 := by
  refine Filter.eventually_atTop.mpr ⟨300, fun m hm q hodd hqpos hqlt hpp => ?_⟩
  obtain ⟨p, a, hp_prime, ha_pos, rfl⟩ := (isPrimePow_nat_iff q).mp hpp
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have hne2 : p ≠ 2 := by
      rintro rfl
      have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      exact hodd.not_two_dvd_nat h2dvd
    omega
  have ha_bound : 30 * a ≤ 19 * (m - 1) := by
    have h3a : 3 ^ a < 2 ^ (m - 1) :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hp3 a) hqlt
    have hpow19 : (3 ^ a) ^ 19 < (2 ^ (m - 1)) ^ 19 :=
      Nat.pow_lt_pow_left h3a (by decide)
    have h30_19 : (2 : ℕ) ^ 30 < 3 ^ 19 := by decide
    have h2_30a : 2 ^ (30 * a) < 2 ^ (19 * (m - 1)) := calc
      2 ^ (30 * a) = (2 ^ 30) ^ a := pow_mul 2 30 a
      _ ≤ (3 ^ 19) ^ a := Nat.pow_le_pow_left h30_19.le a
      _ = (3 ^ a) ^ 19 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 19 a]
      _ < (2 ^ (m - 1)) ^ 19 := hpow19
      _ = 2 ^ (19 * (m - 1)) := by rw [← pow_mul, Nat.mul_comm (m - 1) 19]
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_30a
    omega
  have hg_pow6 : Erdos1160.g (p ^ a) ^ 6 ≤ 2 ^ ((m - 1) * a ^ 2) := by
    have h1 := Nat.pow_le_pow_left (Erdos1160.R2H2R2H3R1H1H2.g_prime_pow_le hp_prime a) 6
    have hexp6 : (a ^ 3 - a) / 6 * 6 ≤ a ^ 3 := by
      calc (a ^ 3 - a) / 6 * 6 ≤ a ^ 3 - a := Nat.div_mul_le_self _ 6
        _ ≤ a ^ 3 := Nat.sub_le _ _
    calc Erdos1160.g (p ^ a) ^ 6
        ≤ (p ^ ((a ^ 3 - a) / 6)) ^ 6 := h1
      _ = p ^ ((a ^ 3 - a) / 6 * 6) := (pow_mul _ _ _).symm
      _ ≤ p ^ (a ^ 3) := Nat.pow_le_pow_right hp_prime.pos hexp6
      _ = (p ^ a) ^ (a ^ 2) := by rw [← pow_mul, show a * a ^ 2 = a ^ 3 by ring]
      _ ≤ (2 ^ (m - 1)) ^ (a ^ 2) := Nat.pow_le_pow_left hqlt.le (a ^ 2)
      _ = 2 ^ ((m - 1) * a ^ 2) := (pow_mul _ _ _).symm
  have hlog : Nat.log 2 (p ^ a) ≤ m - 1 :=
    (Nat.log_lt_of_lt_pow (by omega) hqlt).le
  have hqlog : (p ^ a) ^ (Nat.log 2 (p ^ a)) ≤ 2 ^ ((m - 1) ^ 2) := calc
    (p ^ a) ^ (Nat.log 2 (p ^ a))
        ≤ (2 ^ (m - 1)) ^ (Nat.log 2 (p ^ a)) := Nat.pow_le_pow_left hqlt.le _
    _ ≤ (2 ^ (m - 1)) ^ (m - 1) := Nat.pow_le_pow_right (Nat.two_pow_pos _) hlog
    _ = 2 ^ ((m - 1) ^ 2) := by rw [← pow_mul, sq]
  have hlow := Erdos1160.R2H2R2H3R1H1H2.higman_lower (m - 2) (by omega)
  have hexp : 27 * ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2) + 72 * (m - 2) ^ 2 ≤ 12 * (m - 2) ^ 3 := by
    have ha2 : 900 * a ^ 2 ≤ 361 * (m - 1) ^ 2 := by nlinarith
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    rw [hm1] at ha2 ⊢
    set t := m - 2
    have ht : 298 ≤ t := by omega
    have hmul : 900 * (27 * ((t + 1) * a ^ 2 + 6 * (t + 1) ^ 2) + 72 * t ^ 2) ≤
        900 * (12 * t ^ 3) := by
      have h1 : 900 * ((t + 1) * a ^ 2) ≤ (t + 1) * (361 * (t + 1) ^ 2) := by
        have := Nat.mul_le_mul_left (t + 1) ha2
        linarith
      nlinarith [h1, ht]
    omega
  have hgoal : Erdos1160.g (p ^ a) * (p ^ a) ^ (Nat.log 2 (p ^ a)) ≤ Erdos1160.g (2 ^ (m - 2)) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 162 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (72 * (m - 2) ^ 2)) _ (Nat.two_pow_pos _)
    have hlow6 : 2 ^ (12 * (m - 2) ^ 3) ≤ Erdos1160.g (2 ^ (m - 2)) ^ 162 * 2 ^ (72 * (m - 2) ^ 2) := by
      have h6 := Nat.pow_le_pow_left hlow 6
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h6
      convert h6 using 2 <;> ring
    have hprod6 : (Erdos1160.g (p ^ a) * (p ^ a) ^ (Nat.log 2 (p ^ a))) ^ 6 ≤
        2 ^ ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2) := by
      rw [mul_pow, pow_add]
      exact Nat.mul_le_mul hg_pow6 (by
        calc ((p ^ a) ^ (Nat.log 2 (p ^ a))) ^ 6
            ≤ (2 ^ ((m - 1) ^ 2)) ^ 6 := Nat.pow_le_pow_left hqlog 6
          _ = 2 ^ (6 * (m - 1) ^ 2) := by rw [← pow_mul, Nat.mul_comm])
    have hprod162 : (Erdos1160.g (p ^ a) * (p ^ a) ^ (Nat.log 2 (p ^ a))) ^ 162 ≤
        2 ^ (27 * ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2)) := by
      calc (Erdos1160.g (p ^ a) * (p ^ a) ^ (Nat.log 2 (p ^ a))) ^ 162
          = ((Erdos1160.g (p ^ a) * (p ^ a) ^ (Nat.log 2 (p ^ a))) ^ 6) ^ 27 := by ring
        _ ≤ (2 ^ ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2)) ^ 27 := Nat.pow_le_pow_left hprod6 27
        _ = 2 ^ (27 * ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2)) := by
            rw [← pow_mul, Nat.mul_comm]
    calc (Erdos1160.g (p ^ a) * (p ^ a) ^ (Nat.log 2 (p ^ a))) ^ 162 * 2 ^ (72 * (m - 2) ^ 2)
        ≤ 2 ^ (27 * ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2)) * 2 ^ (72 * (m - 2) ^ 2) :=
          Nat.mul_le_mul_right _ hprod162
      _ = 2 ^ (27 * ((m - 1) * a ^ 2 + 6 * (m - 1) ^ 2) + 72 * (m - 2) ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (12 * (m - 2) ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ Erdos1160.g (2 ^ (m - 2)) ^ 162 * 2 ^ (72 * (m - 2) ^ 2) := hlow6
  exact hgoal.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
