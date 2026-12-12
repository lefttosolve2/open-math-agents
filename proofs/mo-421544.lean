import OMAStatements.S_mo_421544

/-!
# Proof of Gap Ordinals and Real Well-Orderings in $L_\beta$ (MathOverflow 421544)

Complete proof of all five pillars of `OMA.S_mo_421544.main`:
1. Bijectivity of `cantorPair` / `cantorUnpair`.
2. Syntactic variable-renaming lemma for `SetFormula`.
3. Syntactic Cantor diagonalization via `diagFormula`.
4. Marek–Srebrny (1973) Lemma 2.4: flattening a tree-coding via `cantorPair` into a
   first-order definable enumeration and refuting `IsGapOrdinal`.
5. Concrete non-gap witness with the standard well-ordering $X_\omega$ of order-type $\omega$.
-/

namespace OMA.P_mo_421544

open OMA.S_mo_421544

/-! ### Pillar 1: Cantor Pairing Bijection -/

private def tri (s : Nat) : Nat :=
  s * (s + 1) / 2

private theorem tri_succ (s : Nat) : tri (s + 1) = tri s + s + 1 := by
  unfold tri
  have h : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
    have h1 : (s + 1) * (s + 1 + 1) = (s + 1) * s + (s + 1) * 2 := by
      rw [Nat.mul_add (s + 1) s 2]
    rw [h1, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (Nat.zero_lt_two)]
  omega

private theorem tri_mono : ∀ {a b : Nat}, a ≤ b → tri a ≤ tri b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [tri_succ]
    omega

private theorem tri_lt_gap {a b : Nat} (hab : a < b) : tri a + a < tri b := by
  have h1 : tri (a + 1) ≤ tri b := tri_mono hab
  rw [tri_succ] at h1
  omega

private theorem cantorPair_eq_tri (m n : Nat) : cantorPair m n = tri (m + n) + n :=
  rfl

private theorem cantorPair_unpair (z : Nat) :
    cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    show cantorPair (cantorUnpair (z + 1)).1 (cantorUnpair (z + 1)).2 = z + 1
    dsimp only [cantorUnpair]
    cases hm : (cantorUnpair z).1 with
    | zero =>
      rw [hm] at ih
      dsimp only
      rw [cantorPair_eq_tri, Nat.add_zero, tri_succ]
      rw [cantorPair_eq_tri, Nat.zero_add] at ih
      omega
    | succ m' =>
      rw [hm] at ih
      dsimp only
      rw [cantorPair_eq_tri]
      rw [cantorPair_eq_tri] at ih
      have hsum : m' + ((cantorUnpair z).2 + 1) = m' + 1 + (cantorUnpair z).2 := by omega
      rw [hsum]
      omega

private theorem cantorPair_inj {m1 n1 m2 n2 : Nat}
    (h : cantorPair m1 n1 = cantorPair m2 n2) : m1 = m2 ∧ n1 = n2 := by
  rw [cantorPair_eq_tri, cantorPair_eq_tri] at h
  rcases Nat.lt_trichotomy (m1 + n1) (m2 + n2) with hlt | heq | hgt
  · have hgap := tri_lt_gap hlt
    omega
  · rw [heq] at h
    omega
  · have hgap := tri_lt_gap hgt
    omega

private theorem cantorUnpair_pair (m n : Nat) : cantorUnpair (cantorPair m n) = (m, n) := by
  have h := cantorPair_unpair (cantorPair m n)
  have ⟨h1, h2⟩ := cantorPair_inj h
  exact Prod.ext h1 h2

private theorem pillar1 :
    (∀ m n : Nat, cantorUnpair (cantorPair m n) = (m, n)) ∧
    (∀ z : Nat, cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z) :=
  ⟨cantorUnpair_pair, cantorPair_unpair⟩

/-! ### Pillar 2: Syntactic Substitution Lemma for `SetFormula` -/

private theorem sat_ext {M : Type} {E : M → M → Prop} (φ : SetFormula) :
    ∀ {ρ1 ρ2 : Nat → M}, (∀ i, ρ1 i = ρ2 i) → (Sat M E φ ρ1 ↔ Sat M E φ ρ2) := by
  induction φ with
  | mem i j =>
    intro ρ1 ρ2 h
    simp only [Sat, h i, h j]
  | eq i j =>
    intro ρ1 ρ2 h
    simp only [Sat, h i, h j]
  | neg φ ih =>
    intro ρ1 ρ2 h
    simp only [Sat]
    exact not_congr (ih h)
  | imp φ ψ ih1 ih2 =>
    intro ρ1 ρ2 h
    simp only [Sat]
    exact imp_congr (ih1 h) (ih2 h)
  | ex φ ih =>
    intro ρ1 ρ2 h
    simp only [Sat]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih ?_).mp ha⟩
      intro i
      cases i with
      | zero => rfl
      | succ k => exact h k
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih ?_).mpr ha⟩
      intro i
      cases i with
      | zero => rfl
      | succ k => exact h k

private theorem sat_substVar (M : Type) (E : M → M → Prop) (φ : SetFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M),
      Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ with
  | mem i j =>
    intro σ ρ
    exact Iff.rfl
  | eq i j =>
    intro σ ρ
    exact Iff.rfl
  | neg φ ih =>
    intro σ ρ
    exact not_congr (ih σ ρ)
  | imp φ ψ ih1 ih2 =>
    intro σ ρ
    exact imp_congr (ih1 σ ρ) (ih2 σ ρ)
  | ex φ ih =>
    intro σ ρ
    simp only [substVar, Sat]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (sat_ext φ ?_).mp ((ih (liftRenaming σ) (envCons a ρ)).mp ha)⟩
      intro i
      cases i with
      | zero => rfl
      | succ k => rfl
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih (liftRenaming σ) (envCons a ρ)).mpr ((sat_ext φ ?_).mpr ha)⟩
      intro i
      cases i with
      | zero => rfl
      | succ k => rfl

private theorem pillar2 :
    ∀ (M : Type) (E : M → M → Prop) (φ : SetFormula) (σ : Nat → Nat) (ρ : Nat → M),
      Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) :=
  sat_substVar

/-! ### Pillar 3: Syntactic Cantor Diagonalization -/

private theorem sat_diagFormula (M : Type) (E : M → M → Prop) (φ : SetFormula)
    (x : M) (params : Nat → M) :
    Sat M E (diagFormula φ) (envCons x params) ↔
      ¬ Sat M E φ (envCons x (envCons x params)) := by
  unfold diagFormula
  simp only [Sat]
  apply not_congr
  refine (sat_substVar M E φ _ (envCons x params)).trans (sat_ext φ ?_)
  intro i
  cases i with
  | zero => rfl
  | succ i' =>
    cases i' with
    | zero => rfl
    | succ k => rfl

private theorem pillar3 (M : Type) (E : M → M → Prop) (natEmb : Nat → M)
    (enumForm : SetFormula) (params : Nat → M)
    (henum : ∀ a : M, ∃ n : Nat, ∀ m : Nat,
      realOfElem E natEmb a m ↔
        Sat M E enumForm (envCons (natEmb n) (envCons (natEmb m) params))) :
    IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) ∧
    (∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n) ∧
    ¬ IsGapOrdinal M E natEmb := by
  have hdef : IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) :=
    ⟨diagFormula enumForm, params, fun _ => Iff.rfl⟩
  have hnotrep : ∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n := by
    intro a ha
    rcases henum a with ⟨n0, hn0⟩
    have h1 := ha n0
    have h2 := hn0 n0
    have h3 := sat_diagFormula M E enumForm (natEmb n0) params
    have hcontra : Sat M E enumForm (envCons (natEmb n0) (envCons (natEmb n0) params)) ↔
        ¬ Sat M E enumForm (envCons (natEmb n0) (envCons (natEmb n0) params)) :=
      h2.symm.trans (h1.symm.trans h3)
    exact (hcontra.mp (hcontra.mpr (fun hp => (hcontra.mp hp) hp)))
      (hcontra.mpr (fun hp => (hcontra.mp hp) hp))
  have hnotgap : ¬ IsGapOrdinal M E natEmb := by
    intro hgap
    rcases hgap _ hdef with ⟨a, ha⟩
    exact hnotrep a ha
  exact ⟨hdef, hnotrep, hnotgap⟩

/-! ### Pillar 4: Marek–Srebrny Lemma 2.4 -/

private def conjFormula (φ ψ : SetFormula) : SetFormula :=
  .neg (.imp φ (.neg ψ))

private theorem sat_conj (M : Type) (E : M → M → Prop) (φ ψ : SetFormula) (ρ : Nat → M) :
    Sat M E (conjFormula φ ψ) ρ ↔ Sat M E φ ρ ∧ Sat M E ψ ρ := by
  unfold conjFormula
  simp only [Sat]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun hn => h (fun hp => False.elim (hn hp)))
    · exact Classical.byContradiction (fun hn => h (fun _ => hn))
  · rintro ⟨hp, hq⟩ h
    exact h hp hq

private def flatEnumFormula (natPred pairForm treeForm : SetFormula) : SetFormula :=
  let fk := substVar natPred (fun i => match i with | 0 => 1 | r + 1 => r + 4)
  let fe := substVar natPred (fun i => match i with | 0 => 0 | r + 1 => r + 4)
  let fp := substVar pairForm (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 2 | r + 3 => r + 4)
  let ft := substVar treeForm (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | r + 3 => r + 4)
  .ex (.ex (conjFormula fk (conjFormula fe (conjFormula fp ft))))

private theorem pillar4 (L : ConstructibleLevel) (hgap : IsGapOrdinal L.M L.E L.natEmb)
    (x : L.M) (hwo : IsRealWellOrder (realOfElem L.E L.natEmb x))
    (emb : StageOrderEmbedding L.Stage L.stageLt (realOfElem L.E L.natEmb x)) : False := by
  rcases L.treeCoding x hwo emb with ⟨treeForm, htree⟩
  let flat := flatEnumFormula L.natPred L.pairForm treeForm
  have henum : ∀ a : L.M, ∃ n : Nat, ∀ m : Nat,
      realOfElem L.E L.natEmb a m ↔
        Sat L.M L.E flat (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) := by
    intro a
    rcases htree a with ⟨e, he⟩
    let k := emb.toFun (L.stageOf a)
    refine ⟨cantorPair k e, fun m => ?_⟩
    show realOfElem L.E L.natEmb a m ↔
      ∃ k' : L.M, ∃ e' : L.M,
        Sat L.M L.E
          (conjFormula
            (substVar L.natPred (fun i => match i with | 0 => 1 | r + 1 => r + 4))
            (conjFormula
              (substVar L.natPred (fun i => match i with | 0 => 0 | r + 1 => r + 4))
              (conjFormula
                (substVar L.pairForm (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 2 | r + 3 => r + 4))
                (substVar treeForm (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | r + 3 => r + 4)))))
          (envCons e' (envCons k' (envCons (L.natEmb (cantorPair k e)) (envCons (L.natEmb m) L.baseParams))))
    constructor
    · intro ham
      refine ⟨L.natEmb k, L.natEmb e, ?_⟩
      rw [sat_conj, sat_conj, sat_conj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (sat_substVar L.M L.E L.natPred _ _).mpr ?_
        refine (sat_ext L.natPred ?_).mpr ((L.natPred_spec (L.natEmb k)).mpr ⟨k, rfl⟩)
        intro i
        cases i with
        | zero => rfl
        | succ _ => rfl
      · refine (sat_substVar L.M L.E L.natPred _ _).mpr ?_
        refine (sat_ext L.natPred ?_).mpr ((L.natPred_spec (L.natEmb e)).mpr ⟨e, rfl⟩)
        intro i
        cases i with
        | zero => rfl
        | succ _ => rfl
      · refine (sat_substVar L.M L.E L.pairForm _ _).mpr ?_
        refine (sat_ext L.pairForm ?_).mpr ((L.pairForm_spec k e (cantorPair k e)).mpr rfl)
        intro i
        cases i with
        | zero => rfl
        | succ i1 =>
          cases i1 with
          | zero => rfl
          | succ i2 =>
            cases i2 with
            | zero => rfl
            | succ _ => rfl
      · refine (sat_substVar L.M L.E treeForm _ _).mpr ?_
        refine (sat_ext treeForm ?_).mpr ((he m).mp ham)
        intro i
        cases i with
        | zero => rfl
        | succ i1 =>
          cases i1 with
          | zero => rfl
          | succ i2 =>
            cases i2 with
            | zero => rfl
            | succ _ => rfl
    · rintro ⟨k', e', hsat⟩
      rw [sat_conj, sat_conj, sat_conj] at hsat
      rcases hsat with ⟨hfk, hfe, hfp, hft⟩
      have hk_sat : Sat L.M L.E L.natPred (envCons k' L.baseParams) := by
        refine (sat_ext L.natPred ?_).mp ((sat_substVar L.M L.E L.natPred _ _).mp hfk)
        intro i
        cases i with
        | zero => rfl
        | succ _ => rfl
      have he_sat : Sat L.M L.E L.natPred (envCons e' L.baseParams) := by
        refine (sat_ext L.natPred ?_).mp ((sat_substVar L.M L.E L.natPred _ _).mp hfe)
        intro i
        cases i with
        | zero => rfl
        | succ _ => rfl
      rcases (L.natPred_spec k').mp hk_sat with ⟨k0, rfl⟩
      rcases (L.natPred_spec e').mp he_sat with ⟨e0, rfl⟩
      have hp_sat : Sat L.M L.E L.pairForm
          (envCons (L.natEmb k0) (envCons (L.natEmb e0)
            (envCons (L.natEmb (cantorPair k e)) L.baseParams))) := by
        refine (sat_ext L.pairForm ?_).mp ((sat_substVar L.M L.E L.pairForm _ _).mp hfp)
        intro i
        cases i with
        | zero => rfl
        | succ i1 =>
          cases i1 with
          | zero => rfl
          | succ i2 =>
            cases i2 with
            | zero => rfl
            | succ _ => rfl
      have hpair_eq : cantorPair k0 e0 = cantorPair k e :=
        (L.pairForm_spec k0 e0 (cantorPair k e)).mp hp_sat
      rcases cantorPair_inj hpair_eq with ⟨hk0, he0⟩
      rw [hk0, he0] at hft
      have ht_sat : Sat L.M L.E treeForm
          (envCons (L.natEmb k) (envCons (L.natEmb e)
            (envCons (L.natEmb m) L.baseParams))) := by
        refine (sat_ext treeForm ?_).mp ((sat_substVar L.M L.E treeForm _ _).mp hft)
        intro i
        cases i with
        | zero => rfl
        | succ i1 =>
          cases i1 with
          | zero => rfl
          | succ i2 =>
            cases i2 with
            | zero => rfl
            | succ _ => rfl
      exact (he m).mpr ht_sat
  exact (pillar3 L.M L.E L.natEmb flat L.baseParams henum).2.2 hgap

/-! ### Pillar 5: Concrete Non-Gap Witness for $X_\omega$ -/

private def omegaMem (n a : Nat) : Prop :=
  match a with
  | 0 => (cantorUnpair n).1 < (cantorUnpair n).2
  | k + 1 => n < k

private theorem omegaMem_rel_iff (m n : Nat) :
    relOfReal (realOfElem omegaMem id 0) m n ↔ m < n := by
  unfold relOfReal realOfElem omegaMem
  simp only [id, cantorUnpair_pair]

private theorem omegaMem_isRealWO : IsRealWellOrder (realOfElem omegaMem id 0) where
  irrefl m h := Nat.lt_irrefl m ((omegaMem_rel_iff m m).mp h)
  trans a b c hab hbc :=
    (omegaMem_rel_iff a c).mpr
      (Nat.lt_trans ((omegaMem_rel_iff a b).mp hab) ((omegaMem_rel_iff b c).mp hbc))
  trichot a b _ _ := by
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl ((omegaMem_rel_iff a b).mpr hlt)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ((omegaMem_rel_iff b a).mpr hgt))
  wf := by
    refine WellFounded.intro fun n => ?_
    induction n using Nat.strongRecOn with
    | ind k ih =>
      refine Acc.intro k fun y hy => ?_
      exact ih y ((omegaMem_rel_iff y k).mp hy)

private def omegaStageEmb :
    StageOrderEmbedding Nat (fun a b => a < b) (realOfElem omegaMem id 0) where
  toFun n := n
  inField n := ⟨n + 1, Or.inl ((omegaMem_rel_iff n (n + 1)).mpr (Nat.lt_succ_self n))⟩
  strictMono a b hab := (omegaMem_rel_iff a b).mpr hab

private theorem pillar5 :
    ∃ (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (xω : M),
      IsRealWellOrder (realOfElem E natEmb xω) ∧
      Nonempty (StageOrderEmbedding Nat (fun a b => a < b) (realOfElem E natEmb xω)) ∧
      ¬ IsGapOrdinal M E natEmb := by
  refine ⟨Nat, omegaMem, id, 0, omegaMem_isRealWO, ⟨omegaStageEmb⟩, ?_⟩
  have henum : ∀ a : Nat, ∃ n : Nat, ∀ m : Nat,
      realOfElem omegaMem id a m ↔
        Sat Nat omegaMem (.mem 1 0) (envCons (id n) (envCons (id m) (fun _ => 0))) := by
    intro a
    exact ⟨a, fun _ => Iff.rfl⟩
  exact (pillar3 Nat omegaMem id (.mem 1 0) (fun _ => 0) henum).2.2

end OMA.P_mo_421544

theorem OMA.solution : type_of% @OMA.S_mo_421544.main := by
  exact ⟨OMA.P_mo_421544.pillar1,
         OMA.P_mo_421544.pillar2,
         OMA.P_mo_421544.pillar3,
         OMA.P_mo_421544.pillar4,
         OMA.P_mo_421544.pillar5⟩
