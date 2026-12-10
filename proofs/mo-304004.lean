import OMAStatements.S_mo_304004

/-!
# Proof of MathOverflow 304004: How many non-isomorphic groups share the same character table?

We prove all three parts of `OMA.S_mo_304004.main`:
1. Explicit 5x5 irreducible complex character tables for `DihedralGroup 4` ($D_8$) and
   `QuaternionGroup 2` ($Q_8$), showing `SameCharacterTable (DihedralGroup 4) (QuaternionGroup 2)`
   and `IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2)` (6 vs. 2 elements satisfying $g^2 = 1$).
2. Closure of character tables under direct products (via Kronecker products of matrix
   representations) and transport along group isomorphisms, yielding for every `n : ℕ` that all
   `n + 1` groups `GroupFamily n a` (`a : Fin (n + 1)`) have order `8 ^ n`, share the exact same
   character table, and are pairwise non-isomorphic (having `3 ^ a.val * 2 ^ n` elements with
   $g^2 = 1$).
3. Order determination (`SameCharacterTable G H → Fintype.card H = Fintype.card G`) and the
   finiteness upper bound `k ≤ |G| ^ (|G| * |G|)` for pairwise non-isomorphic groups sharing the
   character table of any fixed finite group `G`.
-/

namespace OMA.P_mo_304004

open OMA.S_mo_304004

/-! ### Section 1: Basic Character Properties & Finiteness Upper Bound -/

private lemma repChar_one {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    repChar ρ 1 = (d : ℂ) := by
  simp [repChar, Matrix.trace_one]

private lemma sameCharacterTable_card_eq {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    (h : SameCharacterTable G H) :
    Fintype.card H = Fintype.card G := by
  rcases h with ⟨TG, TH, eIrr, eConj, h1, hval⟩
  let _ : Fintype TG.I := TG.instFintype
  let _ : Fintype TH.I := TH.instFintype
  have hdeg : ∀ i : TG.I, TG.deg i = TH.deg (eIrr i) := by
    intro i
    have hEq := hval i 1 1 h1
    rw [repChar_one, repChar_one] at hEq
    exact Nat.cast_injective hEq
  calc
    Fintype.card H = ∑ j : TH.I, TH.deg j ^ 2 := TH.sum_sq_deg.symm
    _ = ∑ i : TG.I, TH.deg (eIrr i) ^ 2 := (Equiv.sum_comp eIrr (fun j => TH.deg j ^ 2)).symm
    _ = ∑ i : TG.I, TG.deg i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdeg i]
    _ = Fintype.card G := TG.sum_sq_deg

private lemma card_pairwise_noniso_le {G : Type} [Group G] [Fintype G]
    (k : ℕ) (H : Fin k → Type) [∀ r, Group (H r)] [∀ r, Fintype (H r)]
    (hcard : ∀ r, Fintype.card (H r) = Fintype.card G)
    (hnoniso : ∀ r s, r ≠ s → IsEmpty (H r ≃* H s)) :
    k ≤ Fintype.card G ^ (Fintype.card G * Fintype.card G) := by
  let m := Fintype.card G
  let e : ∀ r : Fin k, H r ≃ Fin m := fun r => Fintype.equivFinOfCardEq (hcard r)
  let mulOp : Fin k → (Fin m → Fin m → Fin m) :=
    fun r x y => e r ((e r).symm x * (e r).symm y)
  have hinj : Function.Injective mulOp := by
    intro r s hrs
    by_contra hne
    have hmul : ∀ a b : H r,
        (e s).symm (e r (a * b)) = (e s).symm (e r a) * (e s).symm (e r b) := by
      intro a b
      have hxy := congrFun (congrFun hrs (e r a)) (e r b)
      simp only [mulOp, Equiv.symm_apply_apply] at hxy
      rw [hxy, Equiv.symm_apply_apply]
    let φ : H r ≃* H s :=
      { toEquiv := (e r).trans (e s).symm
        map_mul' := hmul }
    exact (hnoniso r s hne).false φ
  have hle := Fintype.card_le_of_injective mulOp hinj
  simpa [m, Fintype.card_fun, pow_mul] using hle

/-! ### Section 2: Witness Infrastructure, Transport, Trivial Group, and Kronecker Product -/

private structure SameCharTableWitness {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    (TG : CharacterTable G) (TH : CharacterTable H) where
  eIrr : TG.I ≃ TH.I
  eConj : ConjClasses G ≃ ConjClasses H
  map_one : eConj (ConjClasses.mk (1 : G)) = ConjClasses.mk (1 : H)
  map_char : ∀ (i : TG.I) (g : G) (h : H),
    eConj (ConjClasses.mk g) = ConjClasses.mk h →
    repChar (TG.rep i) g = repChar (TH.rep (eIrr i)) h

private lemma SameCharTableWitness.toProp {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    {TG : CharacterTable G} {TH : CharacterTable H}
    (w : SameCharTableWitness TG TH) : SameCharacterTable G H :=
  ⟨TG, TH, w.eIrr, w.eConj, w.map_one, w.map_char⟩

private lemma repChar_conj_eq {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) {g h : G} (hconj : IsConj g h) :
    repChar ρ g = repChar ρ h := by
  rw [isConj_iff] at hconj
  rcases hconj with ⟨c, rfl⟩
  simp only [repChar, map_mul]
  rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

private def SameCharTableWitness.refl {G : Type*} [Group G] [Fintype G]
    (TG : CharacterTable G) : SameCharTableWitness TG TG where
  eIrr := Equiv.refl _
  eConj := Equiv.refl _
  map_one := rfl
  map_char := by
    intro i g h hgh
    exact repChar_conj_eq (TG.rep i) (ConjClasses.mk_eq_mk_iff_isConj.mp hgh)

private def SameCharTableWitness.symm {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    {TG : CharacterTable G} {TH : CharacterTable H}
    (w : SameCharTableWitness TG TH) : SameCharTableWitness TH TG where
  eIrr := w.eIrr.symm
  eConj := w.eConj.symm
  map_one := by
    rw [Equiv.symm_apply_eq]
    exact w.map_one.symm
  map_char := by
    intro j h g hhg
    have hgh : w.eConj (ConjClasses.mk g) = ConjClasses.mk h := by
      rw [← hhg, Equiv.apply_symm_apply]
    have hEq := w.map_char (w.eIrr.symm j) g h hgh
    rw [w.eIrr.apply_symm_apply] at hEq
    exact hEq.symm

private def SameCharTableWitness.trans {G H K : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H] [Group K] [Fintype K]
    {TG : CharacterTable G} {TH : CharacterTable H} {TK : CharacterTable K}
    (w₁ : SameCharTableWitness TG TH) (w₂ : SameCharTableWitness TH TK) :
    SameCharTableWitness TG TK where
  eIrr := w₁.eIrr.trans w₂.eIrr
  eConj := w₁.eConj.trans w₂.eConj
  map_one := by
    simp [Equiv.trans_apply, w₁.map_one, w₂.map_one]
  map_char := by
    intro i g k hgk
    obtain ⟨h, hh⟩ := ConjClasses.mk_surjective (w₁.eConj (ConjClasses.mk g))
    have h1 : w₁.eConj (ConjClasses.mk g) = ConjClasses.mk h := hh.symm
    have h2 : w₂.eConj (ConjClasses.mk h) = ConjClasses.mk k := by
      rw [← h1]
      exact hgk
    exact (w₁.map_char i g h h1).trans (w₂.map_char (w₁.eIrr i) h k h2)

private def conjClassesEquivOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e.symm (e g)) = ConjClasses.mk g
    simp
  right_inv c := by
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e (e.symm h)) = ConjClasses.mk h
    simp

private def transportCharacterTable {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (TG : CharacterTable G) : CharacterTable H where
  I := TG.I
  instFintype := TG.instFintype
  instDecidableEq := TG.instDecidableEq
  deg := TG.deg
  deg_pos := TG.deg_pos
  rep i := (TG.rep i).comp e.symm.toMonoidHom
  equivConjClasses := by
    rcases TG.equivConjClasses with ⟨eC⟩
    exact ⟨eC.trans (conjClassesEquivOfMulEquiv e)⟩
  orthonormal := by
    intro i j
    have hsum : ∑ h : H, repChar ((TG.rep i).comp e.symm.toMonoidHom) h *
        starRingEnd ℂ (repChar ((TG.rep j).comp e.symm.toMonoidHom) h) =
        ∑ g : G, repChar (TG.rep i) g * starRingEnd ℂ (repChar (TG.rep j) g) := by
      simpa [repChar] using
        (Equiv.sum_comp e.symm.toEquiv
          (fun g => repChar (TG.rep i) g * starRingEnd ℂ (repChar (TG.rep j) g)))
    rw [hsum, TG.orthonormal i j, Fintype.card_congr e.toEquiv]
  sum_sq_deg := by
    rw [TG.sum_sq_deg, Fintype.card_congr e.toEquiv]

private def witnessOfMulEquiv {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (TG : CharacterTable G) :
    SameCharTableWitness TG (transportCharacterTable e TG) where
  eIrr := Equiv.refl _
  eConj := conjClassesEquivOfMulEquiv e
  map_one := by
    change ConjClasses.mk (e 1) = ConjClasses.mk 1
    simp
  map_char := by
    intro i g h hgh
    have hconj : IsConj (e g) h := by
      have : ConjClasses.mk (e g) = ConjClasses.mk h := hgh
      exact ConjClasses.mk_eq_mk_iff_isConj.mp this
    have hconjG : IsConj g (e.symm h) := by
      rw [isConj_iff] at hconj ⊢
      rcases hconj with ⟨c, hc⟩
      refine ⟨e.symm c, ?_⟩
      apply e.injective
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
      exact hc
    exact repChar_conj_eq (TG.rep i) hconjG

private def trivialCharacterTable : CharacterTable PUnit where
  I := PUnit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := fun _ => 1
  deg_pos := fun _ => Nat.one_pos
  rep := fun _ =>
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (Matrix.one_mul 1).symm }
  equivConjClasses :=
    ⟨{ toFun := fun _ => ConjClasses.mk PUnit.unit
       invFun := fun _ => PUnit.unit
       left_inv := fun _ => rfl
       right_inv := fun c => by
         obtain ⟨u, rfl⟩ := ConjClasses.mk_surjective c
         cases u
         rfl }⟩
  orthonormal := by
    intro i j
    cases i; cases j
    simp [repChar, Matrix.trace_one]
  sum_sq_deg := by
    simp

private lemma isConj_prod_iff {G H : Type*} [Group G] [Group H]
    (p q : G × H) : IsConj p q ↔ IsConj p.1 q.1 ∧ IsConj p.2 q.2 := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨c.1, congrArg Prod.fst hc⟩, ⟨c.2, congrArg Prod.snd hc⟩⟩
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂⟩

private def conjClassesProdEquiv (G H : Type*) [Group G] [Group H] :
    ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H where
  toFun c := (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c)
  invFun p :=
    Quotient.liftOn₂ p.1 p.2 (fun g h => ConjClasses.mk (g, h)) (by
      intro g₁ h₁ g₂ h₂ hg hh
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_prod_iff _ _).mpr ⟨hg, hh⟩))
  left_inv c := by
    obtain ⟨⟨g, h⟩, rfl⟩ := ConjClasses.mk_surjective c
    rfl
  right_inv p := by
    rcases p with ⟨c₁, c₂⟩
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective c₂
    rfl

private noncomputable def kroneckerRep {G H : Type*} [Group G] [Group H] {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : H →* Matrix (Fin d₂) (Fin d₂) ℂ) :
    G × H →* Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ where
  toFun p x y :=
    ρ₁ p.1 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
      ρ₂ p.2 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
  map_one' := by
    ext x y
    change ρ₁ 1 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
        ρ₂ 1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 =
      (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) x y
    rw [map_one, map_one]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hne : finProdFinEquiv.symm x ≠ finProdFinEquiv.symm y :=
        fun h => hxy (finProdFinEquiv.symm.injective h)
      rw [Matrix.one_apply_ne hxy]
      by_cases h1 : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
      · have h2 : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 :=
          fun h2 => hne (Prod.ext h1 h2)
        rw [Matrix.one_apply_ne h2, mul_zero]
      · rw [Matrix.one_apply_ne h1, zero_mul]
  map_mul' := by
    intro p q
    ext x y
    change ρ₁ (p.1 * q.1) (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
        ρ₂ (p.2 * q.2) (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 =
      ∑ z : Fin (d₁ * d₂),
        (ρ₁ p.1 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm z).1 *
          ρ₂ p.2 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm z).2) *
        (ρ₁ q.1 (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm y).1 *
          ρ₂ q.2 (finProdFinEquiv.symm z).2 (finProdFinEquiv.symm y).2)
    rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    rw [← Fintype.sum_prod_type']
    have hcomp := Equiv.sum_comp finProdFinEquiv.symm
      (fun z : Fin d₁ × Fin d₂ =>
        (ρ₁ p.1 (finProdFinEquiv.symm x).1 z.1 * ρ₁ q.1 z.1 (finProdFinEquiv.symm y).1) *
        (ρ₂ p.2 (finProdFinEquiv.symm x).2 z.2 * ρ₂ q.2 z.2 (finProdFinEquiv.symm y).2))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring

private lemma repChar_kroneckerRep {G H : Type*} [Group G] [Group H] {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : H →* Matrix (Fin d₂) (Fin d₂) ℂ)
    (p : G × H) :
    repChar (kroneckerRep ρ₁ ρ₂) p = repChar ρ₁ p.1 * repChar ρ₂ p.2 := by
  simp only [repChar, Matrix.trace, Matrix.diag, kroneckerRep, MonoidHom.coe_mk]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm
    (fun z : Fin d₁ × Fin d₂ => ρ₁ p.1 z.1 z.1 * ρ₂ p.2 z.2 z.2)

private noncomputable def prodCharacterTable {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    (TG : CharacterTable G) (TH : CharacterTable H) : CharacterTable (G × H) where
  I := TG.I × TH.I
  instFintype := @instFintypeProd _ _ TG.instFintype TH.instFintype
  instDecidableEq := @instDecidableEqProd _ _ TG.instDecidableEq TH.instDecidableEq
  deg p := TG.deg p.1 * TH.deg p.2
  deg_pos p := Nat.mul_pos (TG.deg_pos p.1) (TH.deg_pos p.2)
  rep p := kroneckerRep (TG.rep p.1) (TH.rep p.2)
  equivConjClasses := by
    rcases TG.equivConjClasses with ⟨eG⟩
    rcases TH.equivConjClasses with ⟨eH⟩
    exact ⟨(Equiv.prodCongr eG eH).trans (conjClassesProdEquiv G H).symm⟩
  orthonormal := by
    intro i j
    have hsum :
        ∑ p : G × H, repChar (kroneckerRep (TG.rep i.1) (TH.rep i.2)) p *
          starRingEnd ℂ (repChar (kroneckerRep (TG.rep j.1) (TH.rep j.2)) p) =
        (∑ g : G, repChar (TG.rep i.1) g * starRingEnd ℂ (repChar (TG.rep j.1) g)) *
        (∑ h : H, repChar (TH.rep i.2) h * starRingEnd ℂ (repChar (TH.rep j.2) h)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      rw [repChar_kroneckerRep, repChar_kroneckerRep, map_mul]
      ring
    rw [hsum, TG.orthonormal i.1 j.1, TH.orthonormal i.2 j.2]
    by_cases h1 : i.1 = j.1
    · by_cases h2 : i.2 = j.2
      · have hij : i = j := Prod.ext h1 h2
        simp [hij, Fintype.card_prod]
      · have hij : i ≠ j := fun h => h2 (congrArg Prod.snd h)
        simp [h1, h2, hij]
    · have hij : i ≠ j := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hij]
  sum_sq_deg := by
    let _ : Fintype TG.I := TG.instFintype
    let _ : Fintype TH.I := TH.instFintype
    change ∑ p : TG.I × TH.I, (TG.deg p.1 * TH.deg p.2) ^ 2 = Fintype.card (G × H)
    rw [Fintype.sum_prod_type]
    have hmul : (∑ i : TG.I, ∑ j : TH.I, (TG.deg i * TH.deg j) ^ 2) =
        (∑ i : TG.I, TG.deg i ^ 2) * (∑ j : TH.I, TH.deg j ^ 2) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul, TG.sum_sq_deg, TH.sum_sq_deg, Fintype.card_prod]

private noncomputable def SameCharTableWitness.prod {G₁ G₂ H₁ H₂ : Type*}
    [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    {TG₁ : CharacterTable G₁} {TG₂ : CharacterTable G₂}
    {TH₁ : CharacterTable H₁} {TH₂ : CharacterTable H₂}
    (w₁ : SameCharTableWitness TG₁ TH₁)
    (w₂ : SameCharTableWitness TG₂ TH₂) :
    SameCharTableWitness (prodCharacterTable TG₁ TG₂) (prodCharacterTable TH₁ TH₂) where
  eIrr := Equiv.prodCongr w₁.eIrr w₂.eIrr
  eConj := (conjClassesProdEquiv G₁ G₂).trans
    ((Equiv.prodCongr w₁.eConj w₂.eConj).trans (conjClassesProdEquiv H₁ H₂).symm)
  map_one := by
    change (conjClassesProdEquiv H₁ H₂).symm
      (w₁.eConj (ConjClasses.mk (1 : G₁)), w₂.eConj (ConjClasses.mk (1 : G₂))) =
      ConjClasses.mk ((1 : H₁), (1 : H₂))
    rw [w₁.map_one, w₂.map_one]
    rfl
  map_char := by
    intro i p q hpq
    have hpair : (w₁.eConj (ConjClasses.mk p.1), w₂.eConj (ConjClasses.mk p.2)) =
        (ConjClasses.mk q.1, ConjClasses.mk q.2) := by
      have h' := congrArg (conjClassesProdEquiv H₁ H₂) hpq
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
      exact h'
    have h1 := w₁.map_char i.1 p.1 q.1 (congrArg Prod.fst hpair)
    have h2 := w₂.map_char i.2 p.2 q.2 (congrArg Prod.snd hpair)
    change repChar (kroneckerRep (TG₁.rep i.1) (TG₂.rep i.2)) p =
      repChar (kroneckerRep (TH₁.rep (w₁.eIrr i.1)) (TH₂.rep (w₂.eIrr i.2))) q
    rw [repChar_kroneckerRep, repChar_kroneckerRep, h1, h2]

/-! ### Section 3: Explicit Character Tables of `DihedralGroup 4` and `QuaternionGroup 2` -/

private def toFin8D8 : DihedralGroup 4 → Fin 8
  | .r 0 => 0
  | .r 1 => 1
  | .r 2 => 2
  | .r 3 => 3
  | .sr 0 => 4
  | .sr 1 => 5
  | .sr 2 => 6
  | .sr 3 => 7

private def ofFin8D8 : Fin 8 → DihedralGroup 4
  | 0 => .r 0
  | 1 => .r 1
  | 2 => .r 2
  | 3 => .r 3
  | 4 => .sr 0
  | 5 => .sr 1
  | 6 => .sr 2
  | 7 => .sr 3

private def equivFin8D8 : Fin 8 ≃ DihedralGroup 4 where
  toFun := ofFin8D8
  invFun := toFin8D8
  left_inv k := by fin_cases k <;> rfl
  right_inv g := by
    cases g with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl

private lemma ofFin8D8_toFin8D8 (g : DihedralGroup 4) : ofFin8D8 (toFin8D8 g) = g :=
  equivFin8D8.apply_symm_apply g

private def toFin8Q8 : QuaternionGroup 2 → Fin 8
  | .a 0 => 0
  | .a 1 => 1
  | .a 2 => 2
  | .a 3 => 3
  | .xa 0 => 4
  | .xa 1 => 5
  | .xa 2 => 6
  | .xa 3 => 7

private def ofFin8Q8 : Fin 8 → QuaternionGroup 2
  | 0 => .a 0
  | 1 => .a 1
  | 2 => .a 2
  | 3 => .a 3
  | 4 => .xa 0
  | 5 => .xa 1
  | 6 => .xa 2
  | 7 => .xa 3

private def equivFin8Q8 : Fin 8 ≃ QuaternionGroup 2 where
  toFun := ofFin8Q8
  invFun := toFin8Q8
  left_inv k := by fin_cases k <;> rfl
  right_inv g := by
    cases g with
    | a i => fin_cases i <;> rfl
    | xa i => fin_cases i <;> rfl

private lemma ofFin8Q8_toFin8Q8 (g : QuaternionGroup 2) : ofFin8Q8 (toFin8Q8 g) = g :=
  equivFin8Q8.apply_symm_apply g

private def classIdxD8 : DihedralGroup 4 → Fin 5
  | .r 0 => 0
  | .r 2 => 1
  | .r 1 => 2
  | .r 3 => 2
  | .sr 0 => 3
  | .sr 2 => 3
  | .sr 1 => 4
  | .sr 3 => 4

private def classRepD8 : Fin 5 → DihedralGroup 4
  | 0 => .r 0
  | 1 => .r 2
  | 2 => .r 1
  | 3 => .sr 0
  | 4 => .sr 1

private def classIdxQ8 : QuaternionGroup 2 → Fin 5
  | .a 0 => 0
  | .a 2 => 1
  | .a 1 => 2
  | .a 3 => 2
  | .xa 0 => 3
  | .xa 2 => 3
  | .xa 1 => 4
  | .xa 3 => 4

private def classRepQ8 : Fin 5 → QuaternionGroup 2
  | 0 => .a 0
  | 1 => .a 2
  | 2 => .a 1
  | 3 => .xa 0
  | 4 => .xa 1

private lemma isConj_D8_iff (x y : DihedralGroup 4) :
    IsConj x y ↔ classIdxD8 x = classIdxD8 y := by
  have hdec : ∀ a b : Fin 8,
      (∃ c : Fin 8, ofFin8D8 c * ofFin8D8 a * (ofFin8D8 c)⁻¹ = ofFin8D8 b) ↔
        classIdxD8 (ofFin8D8 a) = classIdxD8 (ofFin8D8 b) := by
    decide
  have hxy := hdec (toFin8D8 x) (toFin8D8 y)
  have hx : ofFin8D8 (toFin8D8 x) = x := ofFin8D8_toFin8D8 x
  have hy : ofFin8D8 (toFin8D8 y) = y := ofFin8D8_toFin8D8 y
  rw [hx, hy] at hxy
  rw [isConj_iff, ← hxy]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨toFin8D8 c, by rwa [ofFin8D8_toFin8D8 c]⟩
  · rintro ⟨c, hc⟩
    exact ⟨ofFin8D8 c, hc⟩

private lemma isConj_Q8_iff (x y : QuaternionGroup 2) :
    IsConj x y ↔ classIdxQ8 x = classIdxQ8 y := by
  have hdec : ∀ a b : Fin 8,
      (∃ c : Fin 8, ofFin8Q8 c * ofFin8Q8 a * (ofFin8Q8 c)⁻¹ = ofFin8Q8 b) ↔
        classIdxQ8 (ofFin8Q8 a) = classIdxQ8 (ofFin8Q8 b) := by
    decide
  have hxy := hdec (toFin8Q8 x) (toFin8Q8 y)
  have hx : ofFin8Q8 (toFin8Q8 x) = x := ofFin8Q8_toFin8Q8 x
  have hy : ofFin8Q8 (toFin8Q8 y) = y := ofFin8Q8_toFin8Q8 y
  rw [hx, hy] at hxy
  rw [isConj_iff, ← hxy]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨toFin8Q8 c, by rwa [ofFin8Q8_toFin8Q8 c]⟩
  · rintro ⟨c, hc⟩
    exact ⟨ofFin8Q8 c, hc⟩

private def conjEquivD8 : Fin 5 ≃ ConjClasses (DihedralGroup 4) where
  toFun k := ConjClasses.mk (classRepD8 k)
  invFun c := Quotient.liftOn c classIdxD8 (fun _ _ h => (isConj_D8_iff _ _).mp h)
  left_inv k := by fin_cases k <;> rfl
  right_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    rw [isConj_D8_iff]
    change classIdxD8 (classRepD8 (classIdxD8 g)) = classIdxD8 g
    cases g with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl

private def conjEquivQ8 : Fin 5 ≃ ConjClasses (QuaternionGroup 2) where
  toFun k := ConjClasses.mk (classRepQ8 k)
  invFun c := Quotient.liftOn c classIdxQ8 (fun _ _ h => (isConj_Q8_iff _ _).mp h)
  left_inv k := by fin_cases k <;> rfl
  right_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    rw [isConj_Q8_iff]
    change classIdxQ8 (classRepQ8 (classIdxQ8 g)) = classIdxQ8 g
    cases g with
    | a i => fin_cases i <;> rfl
    | xa i => fin_cases i <;> rfl

private def deg8 : Fin 5 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2

private def sign1D_Z (idx : Fin 4) (isRefl : Bool) (k : ZMod 4) : ℤ :=
  match idx with
  | 0 => 1
  | 1 => if isRefl then -1 else 1
  | 2 => if k.val % 2 = 0 then 1 else -1
  | 3 => if (isRefl != (k.val % 2 = 1)) then -1 else 1

private def signD8_Z (idx : Fin 4) : DihedralGroup 4 → ℤ
  | .r k => sign1D_Z idx false k
  | .sr k => sign1D_Z idx true k

private def signQ8_Z (idx : Fin 4) : QuaternionGroup 2 → ℤ
  | .a k => sign1D_Z idx false k
  | .xa k => sign1D_Z idx true k

private lemma signD8_Z_one (idx : Fin 4) : signD8_Z idx 1 = 1 := by
  revert idx; decide

private lemma signD8_Z_mul (idx : Fin 4) (x y : DihedralGroup 4) :
    signD8_Z idx (x * y) = signD8_Z idx x * signD8_Z idx y := by
  have h : ∀ idx : Fin 4, ∀ a b : Fin 8,
      signD8_Z idx (ofFin8D8 a * ofFin8D8 b) =
        signD8_Z idx (ofFin8D8 a) * signD8_Z idx (ofFin8D8 b) := by
    decide
  simpa [ofFin8D8_toFin8D8] using h idx (toFin8D8 x) (toFin8D8 y)

private lemma signQ8_Z_one (idx : Fin 4) : signQ8_Z idx 1 = 1 := by
  revert idx; decide

private lemma signQ8_Z_mul (idx : Fin 4) (x y : QuaternionGroup 2) :
    signQ8_Z idx (x * y) = signQ8_Z idx x * signQ8_Z idx y := by
  have h : ∀ idx : Fin 4, ∀ a b : Fin 8,
      signQ8_Z idx (ofFin8Q8 a * ofFin8Q8 b) =
        signQ8_Z idx (ofFin8Q8 a) * signQ8_Z idx (ofFin8Q8 b) := by
    decide
  simpa [ofFin8Q8_toFin8Q8] using h idx (toFin8Q8 x) (toFin8Q8 y)

private def rep1D_D8 (idx : Fin 4) : DihedralGroup 4 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ => (signD8_Z idx g : ℂ)
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp [signD8_Z_one]
  map_mul' := by
    intro x y
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, signD8_Z_mul]

private def rep1D_Q8 (idx : Fin 4) : QuaternionGroup 2 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ => (signQ8_Z idx g : ℂ)
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp [signQ8_Z_one]
  map_mul' := by
    intro x y
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, signQ8_Z_mul]

private def mat2D_D8_Z (g : DihedralGroup 4) (i j : Fin 2) : ℤ :=
  match (toFin8D8 g).val, i.val, j.val with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => -1
  | 1, 1, 0 => 1
  | 2, 0, 0 => -1
  | 2, 1, 1 => -1
  | 3, 0, 1 => 1
  | 3, 1, 0 => -1
  | 4, 0, 0 => 1
  | 4, 1, 1 => -1
  | 5, 0, 1 => -1
  | 5, 1, 0 => -1
  | 6, 0, 0 => -1
  | 6, 1, 1 => 1
  | 7, 0, 1 => 1
  | 7, 1, 0 => 1
  | _, _, _ => 0

private lemma mat2D_D8_Z_one (i j : Fin 2) :
    mat2D_D8_Z 1 i j = if i = j then 1 else 0 := by
  revert i j; decide

private lemma mat2D_D8_Z_mul (x y : DihedralGroup 4) (i j : Fin 2) :
    mat2D_D8_Z (x * y) i j =
      mat2D_D8_Z x i 0 * mat2D_D8_Z y 0 j + mat2D_D8_Z x i 1 * mat2D_D8_Z y 1 j := by
  have h : ∀ a b : Fin 8, ∀ i j : Fin 2,
      mat2D_D8_Z (ofFin8D8 a * ofFin8D8 b) i j =
        mat2D_D8_Z (ofFin8D8 a) i 0 * mat2D_D8_Z (ofFin8D8 b) 0 j +
        mat2D_D8_Z (ofFin8D8 a) i 1 * mat2D_D8_Z (ofFin8D8 b) 1 j := by
    decide
  simpa [ofFin8D8_toFin8D8] using h (toFin8D8 x) (toFin8D8 y) i j

private def rep2D_D8 : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := Matrix.of fun i j => (mat2D_D8_Z g i j : ℂ)
  map_one' := by
    ext i j
    simp [Matrix.one_apply, mat2D_D8_Z_one]
  map_mul' := by
    intro x y
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat2D_D8_Z_mul]

private def mat2D_Q8_re (g : QuaternionGroup 2) (i j : Fin 2) : ℤ :=
  match (toFin8Q8 g).val, i.val, j.val with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 2, 0, 0 => -1
  | 2, 1, 1 => -1
  | 4, 0, 1 => -1
  | 4, 1, 0 => 1
  | 6, 0, 1 => 1
  | 6, 1, 0 => -1
  | _, _, _ => 0

private def mat2D_Q8_im (g : QuaternionGroup 2) (i j : Fin 2) : ℤ :=
  match (toFin8Q8 g).val, i.val, j.val with
  | 1, 0, 0 => 1
  | 1, 1, 1 => -1
  | 3, 0, 0 => -1
  | 3, 1, 1 => 1
  | 5, 0, 1 => 1
  | 5, 1, 0 => 1
  | 7, 0, 1 => -1
  | 7, 1, 0 => -1
  | _, _, _ => 0

private lemma mat2D_Q8_one_re (i j : Fin 2) :
    mat2D_Q8_re 1 i j = if i = j then 1 else 0 := by
  revert i j; decide

private lemma mat2D_Q8_one_im (i j : Fin 2) :
    mat2D_Q8_im 1 i j = 0 := by
  revert i j; decide

private lemma mat2D_Q8_mul_re (x y : QuaternionGroup 2) (i j : Fin 2) :
    mat2D_Q8_re (x * y) i j =
      (mat2D_Q8_re x i 0 * mat2D_Q8_re y 0 j - mat2D_Q8_im x i 0 * mat2D_Q8_im y 0 j) +
      (mat2D_Q8_re x i 1 * mat2D_Q8_re y 1 j - mat2D_Q8_im x i 1 * mat2D_Q8_im y 1 j) := by
  have h : ∀ a b : Fin 8, ∀ i j : Fin 2,
      mat2D_Q8_re (ofFin8Q8 a * ofFin8Q8 b) i j =
        (mat2D_Q8_re (ofFin8Q8 a) i 0 * mat2D_Q8_re (ofFin8Q8 b) 0 j -
          mat2D_Q8_im (ofFin8Q8 a) i 0 * mat2D_Q8_im (ofFin8Q8 b) 0 j) +
        (mat2D_Q8_re (ofFin8Q8 a) i 1 * mat2D_Q8_re (ofFin8Q8 b) 1 j -
          mat2D_Q8_im (ofFin8Q8 a) i 1 * mat2D_Q8_im (ofFin8Q8 b) 1 j) := by
    decide
  simpa [ofFin8Q8_toFin8Q8] using h (toFin8Q8 x) (toFin8Q8 y) i j

private lemma mat2D_Q8_mul_im (x y : QuaternionGroup 2) (i j : Fin 2) :
    mat2D_Q8_im (x * y) i j =
      (mat2D_Q8_re x i 0 * mat2D_Q8_im y 0 j + mat2D_Q8_im x i 0 * mat2D_Q8_re y 0 j) +
      (mat2D_Q8_re x i 1 * mat2D_Q8_im y 1 j + mat2D_Q8_im x i 1 * mat2D_Q8_re y 1 j) := by
  have h : ∀ a b : Fin 8, ∀ i j : Fin 2,
      mat2D_Q8_im (ofFin8Q8 a * ofFin8Q8 b) i j =
        (mat2D_Q8_re (ofFin8Q8 a) i 0 * mat2D_Q8_im (ofFin8Q8 b) 0 j +
          mat2D_Q8_im (ofFin8Q8 a) i 0 * mat2D_Q8_re (ofFin8Q8 b) 0 j) +
        (mat2D_Q8_re (ofFin8Q8 a) i 1 * mat2D_Q8_im (ofFin8Q8 b) 1 j +
          mat2D_Q8_im (ofFin8Q8 a) i 1 * mat2D_Q8_re (ofFin8Q8 b) 1 j) := by
    decide
  simpa [ofFin8Q8_toFin8Q8] using h (toFin8Q8 x) (toFin8Q8 y) i j

private lemma complex_mul_re_im (a b c d : ℂ) :
    (a + b * Complex.I) * (c + d * Complex.I) =
      (a * c - b * d) + (a * d + b * c) * Complex.I := by
  calc
    (a + b * Complex.I) * (c + d * Complex.I)
        = a * c + b * d * (Complex.I * Complex.I) + (a * d + b * c) * Complex.I := by ring
    _ = (a * c - b * d) + (a * d + b * c) * Complex.I := by
        rw [Complex.I_mul_I]
        ring

private def rep2D_Q8 : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := Matrix.of fun i j => (mat2D_Q8_re g i j : ℂ) + (mat2D_Q8_im g i j : ℂ) * Complex.I
  map_one' := by
    ext i j
    simp [Matrix.one_apply, mat2D_Q8_one_re, mat2D_Q8_one_im]
  map_mul' := by
    intro x y
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    rw [mat2D_Q8_mul_re x y i j, mat2D_Q8_mul_im x y i j, complex_mul_re_im, complex_mul_re_im]
    push_cast
    ring

private def repD8 : ∀ i : Fin 5, DihedralGroup 4 →* Matrix (Fin (deg8 i)) (Fin (deg8 i)) ℂ
  | 0 => rep1D_D8 0
  | 1 => rep1D_D8 1
  | 2 => rep1D_D8 2
  | 3 => rep1D_D8 3
  | 4 => rep2D_D8

private def repQ8 : ∀ i : Fin 5, QuaternionGroup 2 →* Matrix (Fin (deg8 i)) (Fin (deg8 i)) ℂ
  | 0 => rep1D_Q8 0
  | 1 => rep1D_Q8 1
  | 2 => rep1D_Q8 2
  | 3 => rep1D_Q8 3
  | 4 => rep2D_Q8

private def tableVal8_Z : Fin 5 → Fin 5 → ℤ
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => -1
  | 1, 4 => -1
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 2 => -1
  | 2, 3 => 1
  | 2, 4 => -1
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => -1
  | 3, 3 => -1
  | 3, 4 => 1
  | 4, 0 => 2
  | 4, 1 => -2
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 0

private lemma signD8_Z_eq_table (idx : Fin 4) (g : DihedralGroup 4) :
    signD8_Z idx g = tableVal8_Z idx.castSucc (classIdxD8 g) := by
  have h : ∀ idx : Fin 4, ∀ a : Fin 8,
      signD8_Z idx (ofFin8D8 a) = tableVal8_Z idx.castSucc (classIdxD8 (ofFin8D8 a)) := by
    decide
  simpa [ofFin8D8_toFin8D8] using h idx (toFin8D8 g)

private lemma signQ8_Z_eq_table (idx : Fin 4) (g : QuaternionGroup 2) :
    signQ8_Z idx g = tableVal8_Z idx.castSucc (classIdxQ8 g) := by
  have h : ∀ idx : Fin 4, ∀ a : Fin 8,
      signQ8_Z idx (ofFin8Q8 a) = tableVal8_Z idx.castSucc (classIdxQ8 (ofFin8Q8 a)) := by
    decide
  simpa [ofFin8Q8_toFin8Q8] using h idx (toFin8Q8 g)

private lemma trace2D_D8_Z_eq_table (g : DihedralGroup 4) :
    mat2D_D8_Z g 0 0 + mat2D_D8_Z g 1 1 = tableVal8_Z 4 (classIdxD8 g) := by
  have h : ∀ a : Fin 8,
      mat2D_D8_Z (ofFin8D8 a) 0 0 + mat2D_D8_Z (ofFin8D8 a) 1 1 =
        tableVal8_Z 4 (classIdxD8 (ofFin8D8 a)) := by
    decide
  simpa [ofFin8D8_toFin8D8] using h (toFin8D8 g)

private lemma trace2D_Q8_re_eq_table (g : QuaternionGroup 2) :
    mat2D_Q8_re g 0 0 + mat2D_Q8_re g 1 1 = tableVal8_Z 4 (classIdxQ8 g) := by
  have h : ∀ a : Fin 8,
      mat2D_Q8_re (ofFin8Q8 a) 0 0 + mat2D_Q8_re (ofFin8Q8 a) 1 1 =
        tableVal8_Z 4 (classIdxQ8 (ofFin8Q8 a)) := by
    decide
  simpa [ofFin8Q8_toFin8Q8] using h (toFin8Q8 g)

private lemma trace2D_Q8_im_eq_zero (g : QuaternionGroup 2) :
    mat2D_Q8_im g 0 0 + mat2D_Q8_im g 1 1 = 0 := by
  have h : ∀ a : Fin 8,
      mat2D_Q8_im (ofFin8Q8 a) 0 0 + mat2D_Q8_im (ofFin8Q8 a) 1 1 = 0 := by
    decide
  simpa [ofFin8Q8_toFin8Q8] using h (toFin8Q8 g)

private lemma repChar_D8_eq (i : Fin 5) (g : DihedralGroup 4) :
    repChar (repD8 i) g = (tableVal8_Z i (classIdxD8 g) : ℂ) := by
  fin_cases i
  · change ∑ _ : Fin 1, (signD8_Z 0 g : ℂ) = (tableVal8_Z 0 (classIdxD8 g) : ℂ)
    simp [signD8_Z_eq_table 0 g]
  · change ∑ _ : Fin 1, (signD8_Z 1 g : ℂ) = (tableVal8_Z 1 (classIdxD8 g) : ℂ)
    simp [signD8_Z_eq_table 1 g]
  · change ∑ _ : Fin 1, (signD8_Z 2 g : ℂ) = (tableVal8_Z 2 (classIdxD8 g) : ℂ)
    simp [signD8_Z_eq_table 2 g]
  · change ∑ _ : Fin 1, (signD8_Z 3 g : ℂ) = (tableVal8_Z 3 (classIdxD8 g) : ℂ)
    simp [signD8_Z_eq_table 3 g]
  · change ∑ k : Fin 2, (mat2D_D8_Z g k k : ℂ) = (tableVal8_Z 4 (classIdxD8 g) : ℂ)
    rw [Fin.sum_univ_two]
    have h := congrArg (Int.cast (R := ℂ)) (trace2D_D8_Z_eq_table g)
    simpa using h

private lemma repChar_Q8_eq (i : Fin 5) (g : QuaternionGroup 2) :
    repChar (repQ8 i) g = (tableVal8_Z i (classIdxQ8 g) : ℂ) := by
  fin_cases i
  · change ∑ _ : Fin 1, (signQ8_Z 0 g : ℂ) = (tableVal8_Z 0 (classIdxQ8 g) : ℂ)
    simp [signQ8_Z_eq_table 0 g]
  · change ∑ _ : Fin 1, (signQ8_Z 1 g : ℂ) = (tableVal8_Z 1 (classIdxQ8 g) : ℂ)
    simp [signQ8_Z_eq_table 1 g]
  · change ∑ _ : Fin 1, (signQ8_Z 2 g : ℂ) = (tableVal8_Z 2 (classIdxQ8 g) : ℂ)
    simp [signQ8_Z_eq_table 2 g]
  · change ∑ _ : Fin 1, (signQ8_Z 3 g : ℂ) = (tableVal8_Z 3 (classIdxQ8 g) : ℂ)
    simp [signQ8_Z_eq_table 3 g]
  · change ∑ k : Fin 2, ((mat2D_Q8_re g k k : ℂ) + (mat2D_Q8_im g k k : ℂ) * Complex.I) =
      (tableVal8_Z 4 (classIdxQ8 g) : ℂ)
    rw [Fin.sum_univ_two]
    have hre := congrArg (Int.cast (R := ℂ)) (trace2D_Q8_re_eq_table g)
    have him := congrArg (Int.cast (R := ℂ)) (trace2D_Q8_im_eq_zero g)
    push_cast at hre him
    calc
      (mat2D_Q8_re g 0 0 : ℂ) + (mat2D_Q8_im g 0 0 : ℂ) * Complex.I +
          ((mat2D_Q8_re g 1 1 : ℂ) + (mat2D_Q8_im g 1 1 : ℂ) * Complex.I)
          = ((mat2D_Q8_re g 0 0 : ℂ) + (mat2D_Q8_re g 1 1 : ℂ)) +
            ((mat2D_Q8_im g 0 0 : ℂ) + (mat2D_Q8_im g 1 1 : ℂ)) * Complex.I := by ring
      _ = (tableVal8_Z 4 (classIdxQ8 g) : ℂ) + 0 * Complex.I := by rw [hre, him]
      _ = (tableVal8_Z 4 (classIdxQ8 g) : ℂ) := by ring

private lemma ortho_D8_Z (i j : Fin 5) :
    ∑ g : DihedralGroup 4, tableVal8_Z i (classIdxD8 g) * tableVal8_Z j (classIdxD8 g) =
      if i = j then (8 : ℤ) else 0 := by
  rw [← Equiv.sum_comp equivFin8D8]
  revert i j; decide

private lemma ortho_Q8_Z (i j : Fin 5) :
    ∑ g : QuaternionGroup 2, tableVal8_Z i (classIdxQ8 g) * tableVal8_Z j (classIdxQ8 g) =
      if i = j then (8 : ℤ) else 0 := by
  rw [← Equiv.sum_comp equivFin8Q8]
  revert i j; decide

private lemma card_D8 : Fintype.card (DihedralGroup 4) = 8 := by
  rw [← Fintype.card_congr equivFin8D8, Fintype.card_fin]

private lemma card_Q8 : Fintype.card (QuaternionGroup 2) = 8 := by
  rw [← Fintype.card_congr equivFin8Q8, Fintype.card_fin]

private def charTableD8 : CharacterTable (DihedralGroup 4) where
  I := Fin 5
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := deg8
  deg_pos i := by fin_cases i <;> decide
  rep := repD8
  equivConjClasses := ⟨conjEquivD8⟩
  orthonormal := by
    intro i j
    rw [card_D8]
    simp_rw [repChar_D8_eq, map_intCast]
    have h := congrArg (Int.cast (R := ℂ)) (ortho_D8_Z i j)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite] using h
  sum_sq_deg := by
    rw [card_D8]
    decide

private def charTableQ8 : CharacterTable (QuaternionGroup 2) where
  I := Fin 5
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := deg8
  deg_pos i := by fin_cases i <;> decide
  rep := repQ8
  equivConjClasses := ⟨conjEquivQ8⟩
  orthonormal := by
    intro i j
    rw [card_Q8]
    simp_rw [repChar_Q8_eq, map_intCast]
    have h := congrArg (Int.cast (R := ℂ)) (ortho_Q8_Z i j)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite] using h
  sum_sq_deg := by
    rw [card_Q8]
    decide

private def witnessD8Q8 : SameCharTableWitness charTableD8 charTableQ8 where
  eIrr := Equiv.refl _
  eConj := conjEquivD8.symm.trans conjEquivQ8
  map_one := by
    change conjEquivQ8 (conjEquivD8.symm (ConjClasses.mk (DihedralGroup.r 0))) =
      ConjClasses.mk (QuaternionGroup.a 0)
    rfl
  map_char := by
    intro i g h hgh
    have hidx : classIdxD8 g = classIdxQ8 h := by
      have h' := congrArg conjEquivQ8.symm hgh
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h'
      exact h'
    let i' : Fin 5 := i
    change repChar (repD8 i') g = repChar (repQ8 i') h
    rw [repChar_D8_eq, repChar_Q8_eq, hidx]

/-! ### Section 4: Involution Counting & Pairwise Non-Isomorphism -/

private def sqOneCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  (Finset.univ.filter (fun g : G => g * g = 1)).card

private lemma sqOneCount_congr {G H : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H]
    (e : G ≃* H) :
    sqOneCount G = sqOneCount H := by
  unfold sqOneCount
  refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← map_mul, hg, map_one]
  · intro g₁ _ g₂ _ h
    exact e.injective h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_mul, hh, map_one]

private lemma sqOneCount_D8 : sqOneCount (DihedralGroup 4) = 6 := by
  unfold sqOneCount
  have hcard :
      (Finset.univ.filter (fun g : DihedralGroup 4 => g * g = 1)).card =
      (Finset.univ.filter (fun k : Fin 8 => ofFin8D8 k * ofFin8D8 k = 1)).card := by
    refine Finset.card_bij (fun g _ => toFin8D8 g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rwa [ofFin8D8_toFin8D8]
    · intro g₁ _ g₂ _ h
      exact equivFin8D8.symm.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨ofFin8D8 k, ?_, equivFin8D8.symm_apply_apply k⟩
      simpa using hk
  rw [hcard]
  decide

private lemma sqOneCount_Q8 : sqOneCount (QuaternionGroup 2) = 2 := by
  unfold sqOneCount
  have hcard :
      (Finset.univ.filter (fun g : QuaternionGroup 2 => g * g = 1)).card =
      (Finset.univ.filter (fun k : Fin 8 => ofFin8Q8 k * ofFin8Q8 k = 1)).card := by
    refine Finset.card_bij (fun g _ => toFin8Q8 g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rwa [ofFin8Q8_toFin8Q8]
    · intro g₁ _ g₂ _ h
      exact equivFin8Q8.symm.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨ofFin8Q8 k, ?_, equivFin8Q8.symm_apply_apply k⟩
      simpa using hk
  rw [hcard]
  decide

private lemma sqOneCount_prod {G H : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] :
    sqOneCount (G × H) = sqOneCount G * sqOneCount H := by
  unfold sqOneCount
  rw [← Finset.card_product]
  congr 1
  ext ⟨g, h⟩
  simp [Prod.ext_iff]

private lemma sqOneCount_pi {n : ℕ} {G : Type*}
    [Group G] [Fintype G] [DecidableEq G] :
    sqOneCount (Fin n → G) = sqOneCount G ^ n := by
  induction n with
  | zero =>
    unfold sqOneCount
    have : (Finset.univ.filter (fun f : Fin 0 → G => f * f = 1)) = Finset.univ := by
      ext f
      simp [funext_iff]
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_zero]
  | succ k ih =>
    let e : (Fin (k + 1) → G) ≃* G × (Fin k → G) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨g, f⟩ => by
          ext <;> rfl
        map_mul' := fun f₁ f₂ => by
          ext <;> rfl }
    rw [sqOneCount_congr e, sqOneCount_prod, ih, pow_succ']

private lemma sqOneCount_groupFamily (n : ℕ) (a : Fin (n + 1)) :
    sqOneCount (GroupFamily n a) = 3 ^ a.val * 2 ^ n := by
  rw [sqOneCount_prod, sqOneCount_pi, sqOneCount_pi, sqOneCount_D8, sqOneCount_Q8]
  have hle : a.val ≤ n := Nat.le_of_lt_succ a.isLt
  have h6 : (6 : ℕ) ^ a.val = 3 ^ a.val * 2 ^ a.val := by
    rw [← mul_pow]
    rfl
  rw [h6, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

private lemma groupFamily_noniso (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) :
    IsEmpty (GroupFamily n a ≃* GroupFamily n b) := by
  refine ⟨fun e => ?_⟩
  have hcnt := sqOneCount_congr e
  rw [sqOneCount_groupFamily, sqOneCount_groupFamily] at hcnt
  have hpow : 3 ^ a.val = 3 ^ b.val := Nat.eq_of_mul_eq_mul_right (by positivity) hcnt
  have hval : a.val = b.val := Nat.pow_right_injective (by decide : 2 ≤ 3) hpow
  exact hab (Fin.ext hval)

private lemma d8_q8_noniso : IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
  refine ⟨fun e => ?_⟩
  have h := sqOneCount_congr e
  rw [sqOneCount_D8, sqOneCount_Q8] at h
  omega

/-! ### Section 5: Iterated Products & `GroupFamily n a` Character Table Equivalence -/

private def iterProd (G : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => G × iterProd G n

local instance iterProdGroup (G : Type) [Group G] : ∀ n, Group (iterProd G n)
  | 0 => inferInstanceAs (Group PUnit)
  | n + 1 => @Prod.instGroup G (iterProd G n) _ (iterProdGroup G n)

local instance iterProdFintype (G : Type) [Fintype G] : ∀ n, Fintype (iterProd G n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd G (iterProd G n) _ (iterProdFintype G n)

private noncomputable def iterProdCharTable {G : Type} [Group G] [Fintype G]
    (TG : CharacterTable G) : ∀ n, CharacterTable (iterProd G n)
  | 0 => trivialCharacterTable
  | n + 1 => prodCharacterTable TG (iterProdCharTable TG n)

private def piToIterProd (G : Type) [Group G] : ∀ n, (Fin n → G) ≃* iterProd G n
  | 0 =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => Fin.elim0
      left_inv := fun f => by ext i; exact Fin.elim0 i
      right_inv := fun u => by cases u; rfl
      map_mul' := fun _ _ => rfl }
  | n + 1 =>
    let split : (Fin (n + 1) → G) ≃* G × (Fin n → G) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨g, f⟩ => by
          ext <;> rfl
        map_mul' := fun f₁ f₂ => by
          ext <;> rfl }
    split.trans (MulEquiv.prodCongr (MulEquiv.refl G) (piToIterProd G n))

private noncomputable def iterProdWitness {G H : Type}
    [Group G] [Fintype G] [Group H] [Fintype H]
    {TG : CharacterTable G} {TH : CharacterTable H}
    (w : SameCharTableWitness TG TH) :
    ∀ n, SameCharTableWitness (iterProdCharTable TG n) (iterProdCharTable TH n)
  | 0 => SameCharTableWitness.refl trivialCharacterTable
  | n + 1 => w.prod (iterProdWitness w n)

private def mulEquivPUnitProd (H : Type*) [Group H] : PUnit × H ≃* H where
  toFun := Prod.snd
  invFun h := (PUnit.unit, h)
  left_inv := fun ⟨u, _⟩ => by cases u; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private noncomputable def punitProdWitness {H : Type*} [Group H] [Fintype H]
    (TH : CharacterTable H) :
    SameCharTableWitness (prodCharacterTable trivialCharacterTable TH) TH where
  eIrr := Equiv.punitProd TH.I
  eConj := conjClassesEquivOfMulEquiv (mulEquivPUnitProd H)
  map_one := rfl
  map_char := by
    intro i p h hph
    have hconj : IsConj p.2 h := ConjClasses.mk_eq_mk_iff_isConj.mp hph
    change repChar (kroneckerRep (trivialCharacterTable.rep i.1) (TH.rep i.2)) p =
      repChar (TH.rep i.2) h
    rw [repChar_kroneckerRep]
    have h1 : repChar (trivialCharacterTable.rep i.1) p.1 = 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
      simp [Matrix.trace_one]
    rw [h1, one_mul]
    exact repChar_conj_eq (TH.rep i.2) hconj

private noncomputable def prodAssocWitness {A B C : Type*}
    [Group A] [Fintype A] [Group B] [Fintype B] [Group C] [Fintype C]
    (TA : CharacterTable A) (TB : CharacterTable B) (TC : CharacterTable C) :
    SameCharTableWitness
      (prodCharacterTable (prodCharacterTable TA TB) TC)
      (prodCharacterTable TA (prodCharacterTable TB TC)) where
  eIrr := Equiv.prodAssoc TA.I TB.I TC.I
  eConj := conjClassesEquivOfMulEquiv (@MulEquiv.prodAssoc A B C _ _ _)
  map_one := rfl
  map_char := by
    intro i p q hpq
    have hconj : IsConj (p.1.1, (p.1.2, p.2)) q := ConjClasses.mk_eq_mk_iff_isConj.mp hpq
    have h1 : IsConj p.1.1 q.1 := ((isConj_prod_iff _ _).mp hconj).1
    have h23 := ((isConj_prod_iff _ _).mp hconj).2
    have h2 : IsConj p.1.2 q.2.1 := ((isConj_prod_iff _ _).mp h23).1
    have h3 : IsConj p.2 q.2.2 := ((isConj_prod_iff _ _).mp h23).2
    change repChar (kroneckerRep (kroneckerRep (TA.rep i.1.1) (TB.rep i.1.2)) (TC.rep i.2)) p =
      repChar (kroneckerRep (TA.rep i.1.1) (kroneckerRep (TB.rep i.1.2) (TC.rep i.2))) q
    rw [repChar_kroneckerRep, repChar_kroneckerRep, repChar_kroneckerRep, repChar_kroneckerRep]
    rw [repChar_conj_eq (TA.rep i.1.1) h1,
        repChar_conj_eq (TB.rep i.1.2) h2,
        repChar_conj_eq (TC.rep i.2) h3,
        mul_assoc]

private noncomputable def castIterProdWitness {G : Type} [Group G] [Fintype G]
    (TG : CharacterTable G) {m n : ℕ} (h : m = n) :
    SameCharTableWitness (iterProdCharTable TG m) (iterProdCharTable TG n) := by
  subst h
  exact SameCharTableWitness.refl (iterProdCharTable TG m)

private noncomputable def appendIterProdWitness {G : Type} [Group G] [Fintype G]
    (TG : CharacterTable G) :
    ∀ a b : ℕ,
      SameCharTableWitness
        (prodCharacterTable (iterProdCharTable TG a) (iterProdCharTable TG b))
        (iterProdCharTable TG (a + b))
  | 0, b =>
      (punitProdWitness (iterProdCharTable TG b)).trans
        (castIterProdWitness TG (Nat.zero_add b).symm)
  | a + 1, b =>
      let hassoc := prodAssocWitness TG (iterProdCharTable TG a) (iterProdCharTable TG b)
      let hstep := (SameCharTableWitness.refl TG).prod (appendIterProdWitness TG a b)
      (hassoc.trans hstep).trans (castIterProdWitness TG (m := (a + b) + 1) (n := a + 1 + b) (by omega))

private noncomputable def groupFamilyToRefWitness (n : ℕ) (a : Fin (n + 1)) :
    Σ T : CharacterTable (GroupFamily n a),
      SameCharTableWitness T (iterProdCharTable charTableD8 n) :=
  let e : GroupFamily n a ≃*
      iterProd (DihedralGroup 4) a.val × iterProd (QuaternionGroup 2) (n - a.val) :=
    MulEquiv.prodCongr
      (piToIterProd (DihedralGroup 4) a.val)
      (piToIterProd (QuaternionGroup 2) (n - a.val))
  let Tmid := prodCharacterTable
    (iterProdCharTable charTableD8 a.val)
    (iterProdCharTable charTableQ8 (n - a.val))
  let Tfam : CharacterTable (GroupFamily n a) := transportCharacterTable e.symm Tmid
  let w1 : SameCharTableWitness Tfam Tmid := (witnessOfMulEquiv e.symm Tmid).symm
  let w2 : SameCharTableWitness Tmid
      (prodCharacterTable
        (iterProdCharTable charTableD8 a.val)
        (iterProdCharTable charTableD8 (n - a.val))) :=
    (SameCharTableWitness.refl (iterProdCharTable charTableD8 a.val)).prod
      (iterProdWitness witnessD8Q8.symm (n - a.val))
  let w3 := appendIterProdWitness charTableD8 a.val (n - a.val)
  let w4 := castIterProdWitness charTableD8 (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt))
  ⟨Tfam, ((w1.trans w2).trans w3).trans w4⟩

private lemma groupFamily_sameCharTable (n : ℕ) (a b : Fin (n + 1)) :
    SameCharacterTable (GroupFamily n a) (GroupFamily n b) := by
  let pa := groupFamilyToRefWitness n a
  let pb := groupFamilyToRefWitness n b
  exact (pa.2.trans pb.2.symm).toProp

private lemma groupFamily_card (n : ℕ) (a : Fin (n + 1)) :
    Fintype.card (GroupFamily n a) = 8 ^ n := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_D8, card_Q8,
      ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)]

end OMA.P_mo_304004

theorem OMA.solution : type_of% @OMA.S_mo_304004.main := by
  refine ⟨⟨OMA.P_mo_304004.witnessD8Q8.toProp, OMA.P_mo_304004.d8_q8_noniso⟩, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_mo_304004.groupFamily_card n,
      OMA.P_mo_304004.groupFamily_noniso n,
      OMA.P_mo_304004.groupFamily_sameCharTable n⟩
  · intro G _ _
    refine ⟨fun H _ _ h => OMA.P_mo_304004.sameCharacterTable_card_eq h, ?_⟩
    intro k H _ _ hsame hnoniso
    exact OMA.P_mo_304004.card_pairwise_noniso_le k H
      (fun r => OMA.P_mo_304004.sameCharacterTable_card_eq (hsame r))
      hnoniso
