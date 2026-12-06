import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R1.H1.R1.H1`:
for every odd `q ≥ 1`, `g (2 * q) ≤ g q * q ^ (Nat.log 2 q)`.

Every finite group `G` of order `2 * q` (`Odd q`) admits an involution `t` (Cauchy)
whose left-regular permutation is a product of `q` disjoint transpositions and hence
has sign `-1`. The kernel `H` of `Equiv.Perm.sign ∘ MulAction.toPermHom G G` is a normal
subgroup of order `q` not containing `t`, so `G` splits as a semidirect product `H ⋊_α C₂`
determined up to isomorphism by the isomorphism class of `H` and the conjugation
automorphism `α ∈ MulAut H`. Since every group of order `q` has a generating set of size
at most `Nat.log 2 q`, `|MulAut H| ≤ q ^ (Nat.log 2 q)`, yielding
`g (2 * q) ≤ g q * q ^ (Nat.log 2 q)`.
-/

open CategoryTheory Erdos1160

namespace Erdos1160.R2H2R2H3R1H1H1

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

lemma finiteGrp_iso_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) :
    Nonempty (X ≅ Y) :=
  ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := X.toGrp) (Y := Y.toGrp) e)⟩

abbrev OrderClasses (n : ℕ) :=
  ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n})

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

lemma exists_log_generators {G : Type*} [Group G] [Finite G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ Nat.log 2 (Nat.card G) := by
  classical
  have haux : ∀ k (A : Subgroup G), A.index = k →
      ∃ T : Finset G, A ⊔ Subgroup.closure (T : Set G) = ⊤ ∧ 2 ^ T.card ≤ A.index := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hidx
      by_cases htop : A = ⊤
      · exact ⟨∅, by simp [htop], by simp [htop]⟩
      have hex : ∃ x : G, x ∉ A := by
        by_contra! hall
        exact htop (top_unique fun x _ => hall x)
      obtain ⟨x, hx⟩ := hex
      let B := A ⊔ Subgroup.closure ({x} : Set G)
      have hlt : A < B := by
        refine lt_of_le_of_ne le_sup_left (fun he => hx ?_)
        rw [he]
        exact (le_sup_right : Subgroup.closure ({x} : Set G) ≤ B)
          (Subgroup.subset_closure (Set.mem_singleton x))
      obtain ⟨T, hgen, hcard⟩ := ih B.index (hidx ▸ Subgroup.index_strictAnti hlt) B rfl
      refine ⟨insert x T, ?_, ?_⟩
      · rw [Finset.coe_insert, ← Set.singleton_union, Subgroup.closure_union, ← sup_assoc]
        exact hgen
      · have hrel0 : A.relIndex B ≠ 0 := by
          change (A.subgroupOf B).index ≠ 0
          exact Subgroup.index_ne_zero_of_finite
        have hrel1 : A.relIndex B ≠ 1 := fun h => hlt.not_ge (Subgroup.relIndex_eq_one.mp h)
        have hrel2 : 2 ≤ A.relIndex B := by omega
        calc 2 ^ (insert x T).card
            ≤ 2 ^ (T.card + 1) := Nat.pow_le_pow_right (by decide) (Finset.card_insert_le x T)
          _ = 2 * 2 ^ T.card := by rw [pow_succ, Nat.mul_comm]
          _ ≤ A.relIndex B * B.index := Nat.mul_le_mul hrel2 hcard
          _ = A.index := Subgroup.relIndex_mul_index hlt.le
  obtain ⟨S, hgen, hpow⟩ := haux (⊥ : Subgroup G).index ⊥ rfl
  rw [bot_sup_eq] at hgen
  rw [Subgroup.index_bot] at hpow
  exact ⟨S, hgen, Nat.le_log_of_pow_le (by decide) hpow⟩

lemma card_mulAut_le_pow_log {G : Type*} [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ (Nat.card G) ^ (Nat.log 2 (Nat.card G)) := by
  classical
  obtain ⟨S, hgen, hcard⟩ := exists_log_generators (G := G)
  let ev : MulAut G → (↥S → G) := fun φ x => φ x.val
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    apply MulEquiv.ext
    intro x
    have hmon : φ₁.toMonoidHom = φ₂.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro s hs
      exact congrFun h ⟨s, hs⟩
    exact DFunLike.congr_fun hmon x
  have hle := Nat.card_le_card_of_injective ev hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hle
  exact hle.trans (Nat.pow_le_pow_right Nat.card_pos hcard)

lemma sign_fpf_involution {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : σ * σ = 1) (hfpf : ∀ x, σ x ≠ x)
    {m : ℕ} (hcard : Fintype.card α = 2 * m) (hodd : Odd m) :
    Equiv.Perm.sign σ = -1 := by
  have hcyc : ∀ c ∈ σ.cycleType, c = 2 := by
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hdvd : c ∣ orderOf σ := Equiv.Perm.dvd_of_mem_cycleType hc
    have ho : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hinv)
    have : c ≤ 2 := Nat.le_of_dvd (by decide) (hdvd.trans ho)
    omega
  have hsupp : σ.support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, hfpf x]
  have hsum : σ.cycleType.sum = 2 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard]
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Multiset.eq_replicate_card.mpr hcyc
  have hcnt : σ.cycleType.card = m := by
    have h := hsum; rw [hrep, Multiset.sum_replicate, smul_eq_mul] at h; omega
  rw [Equiv.Perm.sign_of_cycleType, hsum, hcnt]
  have hodd_exp : Odd (2 * m + m) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨3 * k + 1, by ring⟩
  exact hodd_exp.neg_one_pow

lemma exists_index_two_subgroup {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hG : Nat.card G = 2 * q) (hodd : Odd q) :
    ∃ (H : Subgroup G) (t : G), H.Normal ∧ Nat.card H = q ∧ t * t = 1 ∧ t ∉ H := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hGf : Fintype.card G = 2 * q := by rw [← Nat.card_eq_fintype_card, hG]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; exact dvd_mul_right 2 q)
  have ht2 : t * t = 1 := by rw [← sq, ← ht, pow_orderOf_eq_one]
  have htne : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
  let sgnHom : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hst : sgnHom t = -1 := by
    change Equiv.Perm.sign (MulAction.toPerm t) = -1
    apply sign_fpf_involution _ _ _ hGf hodd
    · ext x; change t * (t * x) = x; rw [← mul_assoc, ht2, one_mul]
    · intro x h; change t * x = x at h; exact htne (mul_right_cancel (h.trans (one_mul x).symm))
  have hsurj : Function.Surjective sgnHom := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one sgnHom⟩
    · exact ⟨t, hst⟩
  let H := sgnHom.ker
  have hidx : H.index = 2 := by
    rw [Subgroup.index_eq_card]
    have e := QuotientGroup.quotientKerEquivOfSurjective sgnHom hsurj
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
  have hHcard : Nat.card H = q := by
    have hm := Subgroup.index_mul_card H
    rw [hidx, hG] at hm; omega
  refine ⟨H, t, sgnHom.normal_ker, hHcard, ht2, ?_⟩
  intro hmem; rw [MonoidHom.mem_ker, hst] at hmem; revert hmem; decide

/-- Any group `G` of order `2 * q` with normal subgroup `H` of order `q` and involution `t ∉ H`
decomposes bijectively as `H × Bool ≃ G` via `(h, b) ↦ h * (if b then t else 1)`. -/
noncomputable def indexTwoCoord {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hG : Nat.card G = 2 * q) (H : Subgroup G) (t : G)
    (hHcard : Nat.card H = q) (ht2 : t * t = 1) (htH : t ∉ H) :
    H × Bool ≃ G := by
  classical
  let f : H × Bool → G := fun p => (p.1 : G) * (if p.2 then t else 1)
  have hinj : Function.Injective f := by
    rintro ⟨h₁, b₁⟩ ⟨h₂, b₂⟩ he
    dsimp only [f] at he
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at he
      exact Prod.ext (Subtype.ext he) rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at he
      exfalso; apply htH
      have ht_eq : t = (h₂ : G)⁻¹ * (h₁ : G) := by
        calc t = (h₂ : G)⁻¹ * ((h₂ : G) * t) := by group
          _ = (h₂ : G)⁻¹ * (h₁ : G) := by rw [← he]
      rw [ht_eq]
      exact H.mul_mem (H.inv_mem h₂.2) h₁.2
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at he
      exfalso; apply htH
      have ht_eq : t = (h₁ : G)⁻¹ * (h₂ : G) := by
        calc t = (h₁ : G)⁻¹ * ((h₁ : G) * t) := by group
          _ = (h₁ : G)⁻¹ * (h₂ : G) := by rw [he]
      rw [ht_eq]
      exact H.mul_mem (H.inv_mem h₁.2) h₂.2
    · simp only [↓reduceIte] at he
      exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hHcard, hG, Nat.mul_comm]
  exact Equiv.ofBijective f hbij

lemma indexTwo_mulEquiv_of_same_action {G₁ G₂ N : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] [Group N] {q : ℕ}
    (hG₁ : Nat.card G₁ = 2 * q) (hG₂ : Nat.card G₂ = 2 * q)
    (H₁ : Subgroup G₁) [H₁.Normal] (t₁ : G₁) (hH₁ : Nat.card H₁ = q) (ht₁ : t₁ * t₁ = 1) (ht₁H : t₁ ∉ H₁)
    (H₂ : Subgroup G₂) [H₂.Normal] (t₂ : G₂) (hH₂ : Nat.card H₂ = q) (ht₂ : t₂ * t₂ = 1) (ht₂H : t₂ ∉ H₂)
    (e₁ : H₁ ≃* N) (e₂ : H₂ ≃* N)
    (hact : ∀ h : H₁, e₁ ⟨t₁ * (h : G₁) * t₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 t₁⟩ =
      e₂ ⟨t₂ * ((e₂.symm (e₁ h) : H₂) : G₂) * t₂⁻¹,
        Subgroup.Normal.conj_mem inferInstance _ (e₂.symm (e₁ h)).2 t₂⟩) :
    Nonempty (G₁ ≃* G₂) := by
  let c₁ := indexTwoCoord hG₁ H₁ t₁ hH₁ ht₁ ht₁H
  let c₂ := indexTwoCoord hG₂ H₂ t₂ hH₂ ht₂ ht₂H
  let e : H₁ ≃* H₂ := e₁.trans e₂.symm
  have he_conj (h : H₁) :
      (e ⟨t₁ * (h : G₁) * t₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 t₁⟩ : G₂) =
        t₂ * (e h : G₂) * t₂⁻¹ := by
    have h1 := congrArg e₂.symm (hact h)
    simp only [MulEquiv.symm_apply_apply] at h1
    exact congrArg Subtype.val h1
  let eqv : G₁ ≃ G₂ := (c₁.symm.trans (Equiv.prodCongr e.toEquiv (Equiv.refl Bool))).trans c₂
  have heqv (h : H₁) (b : Bool) :
      eqv ((h : G₁) * (if b then t₁ else 1)) = (e h : G₂) * (if b then t₂ else 1) := by
    have hc₁ : c₁ (h, b) = (h : G₁) * (if b then t₁ else 1) := rfl
    have hc₂ : c₂ (e h, b) = (e h : G₂) * (if b then t₂ else 1) := rfl
    dsimp only [eqv]
    rw [Equiv.trans_apply, Equiv.trans_apply, ← hc₁, Equiv.symm_apply_apply]
    exact hc₂
  have hinv₁ : t₁⁻¹ = t₁ := inv_eq_of_mul_eq_one_right ht₁
  have hinv₂ : t₂⁻¹ = t₂ := inv_eq_of_mul_eq_one_right ht₂
  refine ⟨{ toEquiv := eqv, map_mul' := ?_ }⟩
  intro x y
  obtain ⟨⟨h₁, b₁⟩, rfl⟩ := c₁.surjective x
  obtain ⟨⟨h₂, b₂⟩, rfl⟩ := c₁.surjective y
  change eqv (((h₁ : G₁) * (if b₁ then t₁ else 1)) * ((h₂ : G₁) * (if b₂ then t₁ else 1))) =
    eqv ((h₁ : G₁) * (if b₁ then t₁ else 1)) * eqv ((h₂ : G₁) * (if b₂ then t₁ else 1))
  rw [heqv h₁ b₁, heqv h₂ b₂]
  let conj₁ : H₁ := ⟨t₁ * (h₂ : G₁) * t₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h₂.2 t₁⟩
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    have hmul : (h₁ : G₁) * (h₂ : G₁) = ((h₁ * h₂ : H₁) : G₁) * (if false then t₁ else 1) := by simp
    rw [hmul, heqv (h₁ * h₂) false, map_mul]; simp
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    have hmul : (h₁ : G₁) * ((h₂ : G₁) * t₁) = ((h₁ * h₂ : H₁) : G₁) * (if true then t₁ else 1) := by
      simp [mul_assoc]
    rw [hmul, heqv (h₁ * h₂) true, map_mul]; simp [mul_assoc]
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    have hmul : (h₁ : G₁) * t₁ * (h₂ : G₁) = ((h₁ * conj₁ : H₁) : G₁) * (if true then t₁ else 1) := by
      simp only [conj₁, Subgroup.coe_mul, ↓reduceIte, hinv₁]
      calc (h₁ : G₁) * t₁ * (h₂ : G₁)
          = (h₁ : G₁) * (t₁ * (h₂ : G₁) * (t₁ * t₁)) := by rw [ht₁, mul_one, mul_assoc]
        _ = (h₁ : G₁) * (t₁ * (h₂ : G₁) * t₁) * t₁ := by group
    rw [hmul, heqv (h₁ * conj₁) true, map_mul, Subgroup.coe_mul, he_conj h₂]
    simp only [↓reduceIte, hinv₂]
    calc (e h₁ : G₂) * (t₂ * (e h₂ : G₂) * t₂) * t₂
        = (e h₁ : G₂) * (t₂ * (e h₂ : G₂) * (t₂ * t₂)) := by group
      _ = (e h₁ : G₂) * t₂ * (e h₂ : G₂) := by rw [ht₂, mul_one, mul_assoc]
  · simp only [↓reduceIte]
    have hmul : (h₁ : G₁) * t₁ * ((h₂ : G₁) * t₁) = ((h₁ * conj₁ : H₁) : G₁) * (if false then t₁ else 1) := by
      simp only [conj₁, Subgroup.coe_mul, Bool.false_eq_true, ↓reduceIte, mul_one, hinv₁]
      group
    rw [hmul, heqv (h₁ * conj₁) false, map_mul, Subgroup.coe_mul, he_conj h₂]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hinv₂]
    group

end Erdos1160.R2H2R2H3R1H1H1

open CategoryTheory Erdos1160 Erdos1160.R2H2R2H3R1H1H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H1_R1.H1 := by
  classical
  intro q hodd hqpos
  let C2 := OrderClasses (2 * q)
  let C1 := OrderClasses q
  letI : Fintype C1 := (classes_finite q).fintype
  letI : Finite C2 := (classes_finite (2 * q)).to_subtype
  let rep1 (c : C1) : FiniteGrp.{0} := Quotient.out c.1
  have hrep1_card (c : C1) : Nat.card (rep1 c) = q := card_out c.2
  letI (c : C1) : Finite (MulAut (rep1 c)) :=
    Finite.of_injective (fun φ : MulAut (rep1 c) => (φ : rep1 c → rep1 c)) DFunLike.coe_injective
  have hdecomp : ∀ x : C2,
      ∃ (H : Subgroup (Quotient.out x.1 : FiniteGrp.{0}))
        (t : (Quotient.out x.1 : FiniteGrp.{0})),
        H.Normal ∧ Nat.card H = q ∧ t * t = 1 ∧ t ∉ H :=
    fun x => exists_index_two_subgroup (card_out x.2) hodd
  let Hsub (x : C2) : Subgroup (Quotient.out x.1 : FiniteGrp.{0}) := (hdecomp x).choose
  let telt (x : C2) : (Quotient.out x.1 : FiniteGrp.{0}) := (hdecomp x).choose_spec.choose
  have hHnorm (x : C2) : (Hsub x).Normal := (hdecomp x).choose_spec.choose_spec.1
  have hHcard (x : C2) : Nat.card (Hsub x) = q := (hdecomp x).choose_spec.choose_spec.2.1
  have ht2 (x : C2) : telt x * telt x = 1 := (hdecomp x).choose_spec.choose_spec.2.2.1
  have htH (x : C2) : telt x ∉ Hsub x := (hdecomp x).choose_spec.choose_spec.2.2.2
  let clsH (x : C2) : C1 :=
    ⟨Quotient.mk _ (FiniteGrp.of (Hsub x)), FiniteGrp.of (Hsub x), hHcard x, rfl⟩
  let eqvH (x : C2) : Hsub x ≃* rep1 (clsH x) := by
    have hi : Nonempty (rep1 (clsH x) ≅ FiniteGrp.of (Hsub x)) :=
      Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Hsub x))
    exact (nonempty_mulEquiv_of_iso hi.some.symm).some
  let conjAut (x : C2) : MulAut (Hsub x) :=
    letI : (Hsub x).Normal := hHnorm x
    { toFun := fun h => ⟨telt x * h.1 * (telt x)⁻¹,
        Subgroup.Normal.conj_mem inferInstance _ h.2 (telt x)⟩
      invFun := fun h => ⟨telt x * h.1 * (telt x)⁻¹,
        Subgroup.Normal.conj_mem inferInstance _ h.2 (telt x)⟩
      left_inv := fun h => Subtype.ext (by
        have hinv : (telt x)⁻¹ = telt x := inv_eq_of_mul_eq_one_right (ht2 x)
        show telt x * (telt x * h.1 * (telt x)⁻¹) * (telt x)⁻¹ = h.1
        rw [hinv]
        calc telt x * (telt x * h.1 * telt x) * telt x
            = (telt x * telt x) * h.1 * (telt x * telt x) := by group
          _ = h.1 := by rw [ht2 x, one_mul, mul_one])
      right_inv := fun h => Subtype.ext (by
        have hinv : (telt x)⁻¹ = telt x := inv_eq_of_mul_eq_one_right (ht2 x)
        show telt x * (telt x * h.1 * (telt x)⁻¹) * (telt x)⁻¹ = h.1
        rw [hinv]
        calc telt x * (telt x * h.1 * telt x) * telt x
            = (telt x * telt x) * h.1 * (telt x * telt x) := by group
          _ = h.1 := by rw [ht2 x, one_mul, mul_one])
      map_mul' := fun a b => Subtype.ext (by
        show telt x * (a.1 * b.1) * (telt x)⁻¹ =
          (telt x * a.1 * (telt x)⁻¹) * (telt x * b.1 * (telt x)⁻¹)
        group) }
  let code (x : C2) : (c : C1) × MulAut (rep1 c) :=
    ⟨clsH x, (eqvH x).symm.trans ((conjAut x).trans (eqvH x))⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have hc : clsH x = clsH y := congrArg Sigma.fst hxy
    have hact_heq : HEq (code x).2 (code y).2 := by rw [hxy]
    let e_y : Hsub y ≃* rep1 (clsH x) := (eqvH y).trans (hc ▸ MulEquiv.refl _)
    have hact_eq : (eqvH x).symm.trans ((conjAut x).trans (eqvH x)) =
        e_y.symm.trans ((conjAut y).trans e_y) := by
      have step : ∀ (c' : C1) (hc' : clsH x = c') (ey : Hsub y ≃* rep1 c'),
          HEq ((eqvH x).symm.trans ((conjAut x).trans (eqvH x)))
              (ey.symm.trans ((conjAut y).trans ey)) →
          (eqvH x).symm.trans ((conjAut x).trans (eqvH x)) =
            (ey.trans (hc' ▸ MulEquiv.refl _)).symm.trans
              ((conjAut y).trans (ey.trans (hc' ▸ MulEquiv.refl _))) := by
        rintro _ rfl ey h
        ext a
        exact congrArg (fun f => f a) (eq_of_heq h)
      exact step (clsH y) hc (eqvH y) hact_heq
    letI : (Hsub x).Normal := hHnorm x
    letI : (Hsub y).Normal := hHnorm y
    have hiso : Nonempty ((Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0})) := by
      apply indexTwo_mulEquiv_of_same_action (card_out x.2) (card_out y.2)
        (Hsub x) (telt x) (hHcard x) (ht2 x) (htH x)
        (Hsub y) (telt y) (hHcard y) (ht2 y) (htH y)
        (eqvH x) e_y
      intro h
      have h1 := DFunLike.congr_fun hact_eq (eqvH x h)
      simpa [MulEquiv.trans_apply, conjAut] using h1
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv hiso.some)
      _ = y.1 := Quotient.out_eq _
  have hle : Nat.card C2 ≤ Nat.card ((c : C1) × MulAut (rep1 c)) :=
    Nat.card_le_card_of_injective code hinj
  rw [Nat.card_sigma] at hle
  have hsum : (∑ c : C1, Nat.card (MulAut (rep1 c))) ≤ ∑ _c : C1, q ^ (Nat.log 2 q) :=
    Finset.sum_le_sum fun c _ => by
      rw [← hrep1_card c]
      exact card_mulAut_le_pow_log
  have hconst : (∑ _c : C1, q ^ (Nat.log 2 q)) = Nat.card C1 * q ^ (Nat.log 2 q) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hfinal := hle.trans (hsum.trans_eq hconst)
  simpa only [g, ← Nat.card_coe_set_eq] using hfinal
