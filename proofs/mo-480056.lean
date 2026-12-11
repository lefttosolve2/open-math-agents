import OMAStatements.S_mo_480056

/-!
Proof of MathOverflow 480056 (positive elementary induction referring to its own
stage comparison relation).

Credit: @bigdegenenergy
-/

namespace OMA.S_mo_480056_Proof

open OMA.S_mo_480056

/-! ### Part 1: Basic properties of `PosFormula.eval`, `stageS`, and `stageR` -/

lemma eval_mono {L : RelSignature} (M : RelStructure L) {k : ℕ} {ar : Fin k → ℕ}
    {P₁ P₂ : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop}
    (hP : ∀ p v, P₁ p v → P₂ p v) :
    ∀ {m : ℕ} (env : Fin m → M.carrier) (φ : PosFormula L ar m),
      PosFormula.eval M P₁ env φ → PosFormula.eval M P₂ env φ
  | _, _, .eq _ _, h => h
  | _, _, .neq _ _, h => h
  | _, _, .rel _ _, h => h
  | _, _, .notRel _ _, h => h
  | _, _, .posRel p _, h => hP p _ h
  | _, env, .and φ₁ φ₂, h => ⟨eval_mono M hP env φ₁ h.1, eval_mono M hP env φ₂ h.2⟩
  | _, env, .or φ₁ φ₂, h =>
      h.elim (fun h₁ => Or.inl (eval_mono M hP env φ₁ h₁))
             (fun h₂ => Or.inr (eval_mono M hP env φ₂ h₂))
  | _, env, .all φ, h => fun a => eval_mono M hP (Fin.cons a env) φ (h a)
  | _, env, .ex φ, h => Exists.elim h fun a ha => ⟨a, eval_mono M hP (Fin.cons a env) φ ha⟩

lemma eval_congr {L : RelSignature} (M : RelStructure L) {k : ℕ} {ar : Fin k → ℕ}
    {P₁ P₂ : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop}
    (hP : ∀ p v, P₁ p v ↔ P₂ p v) {m : ℕ} (env : Fin m → M.carrier) (φ : PosFormula L ar m) :
    PosFormula.eval M P₁ env φ ↔ PosFormula.eval M P₂ env φ :=
  ⟨eval_mono M (fun p v h => (hP p v).mp h) env φ,
   eval_mono M (fun p v h => (hP p v).mpr h) env φ⟩

lemma stageS_zero {L : RelSignature} (M : RelStructure L) (φ : PosFormula L stageArity 1) :
    stageS M φ 0 = ∅ := by
  classical
  unfold stageS
  rw [WellFounded.fix_eq]
  simp

lemma stageS_limit {L : RelSignature} (M : RelStructure L) (φ : PosFormula L stageArity 1)
    {γ : Ordinal.{0}} (hγ : Order.IsSuccLimit γ) :
    stageS M φ γ = ⋃ (β : Ordinal.{0}) (_ : β < γ), stageS M φ β := by
  classical
  have hγ0 : γ ≠ 0 := hγ.ne_bot
  unfold stageS
  rw [WellFounded.fix_eq]
  simp [hγ0, hγ]

lemma stageS_succ {L : RelSignature} (M : RelStructure L) (φ : PosFormula L stageArity 1)
    (δ : Ordinal.{0}) :
    stageS M φ (δ + 1) =
      {x : M.carrier |
        PosFormula.eval M (stageInterp (stageS M φ δ) (stageR M φ δ)) (fun _ => x) φ} := by
  classical
  have h0 : δ + 1 ≠ 0 := by
    intro h
    have hlt : δ < δ + 1 := Order.lt_succ δ
    rw [h] at hlt
    exact not_lt_of_ge zero_le hlt
  have hlim : ¬ Order.IsSuccLimit (δ + 1) := Order.not_isSuccLimit_add_one δ
  have hsucc : ∃ δ' : Ordinal.{0}, δ + 1 = δ' + 1 := ⟨δ, rfl⟩
  have hchoose : Classical.choose hsucc = δ := by
    have heq : δ + 1 = Classical.choose hsucc + 1 := Classical.choose_spec hsucc
    have hs : Order.succ δ = Order.succ (Classical.choose hsucc) := by
      simp only [Order.succ_eq_add_one]
      exact heq
    exact (Order.succ_eq_succ_iff.mp hs).symm
  conv_lhs => unfold stageS
  rw [WellFounded.fix_eq]
  simp only [h0, ↓reduceDIte, hlim, hsucc]
  ext x
  simp only [Set.mem_ofPred_eq]
  apply eval_congr
  intro p v
  match p with
  | ⟨0, _⟩ =>
    simp only [stageInterp]
    rw [hchoose]
    rfl
  | ⟨1, _⟩ =>
    simp only [stageInterp, stageR]
    constructor
    · rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
      rw [hchoose] at hj
      exact ⟨ι, j, hι, hj, hx, hy, hmin⟩
    · rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
      refine ⟨ι, j, hι, ?_, hx, hy, hmin⟩
      rwa [hchoose]

lemma stageR_mono {L : RelSignature} (M : RelStructure L) (φ : PosFormula L stageArity 1)
    {α β : Ordinal.{0}} (hαβ : α ≤ β) {x y : M.carrier} :
    stageR M φ α x y → stageR M φ β x y := by
  rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
  exact ⟨ι, j, hι, hj.trans hαβ, hx, hy, hmin⟩

lemma stageInterp_mono {A : Type} {S₁ S₂ : Set A} {R₁ R₂ : A → A → Prop}
    (hS : S₁ ⊆ S₂) (hR : ∀ x y, R₁ x y → R₂ x y) :
    ∀ p v, stageInterp S₁ R₁ p v → stageInterp S₂ R₂ p v
  | ⟨0, _⟩, _, h => hS h
  | ⟨1, _⟩, _, h => hR _ _ h

lemma stageS_mono {L : RelSignature} (M : RelStructure L) (φ : PosFormula L stageArity 1) :
    ∀ {α β : Ordinal.{0}}, α ≤ β → stageS M φ α ⊆ stageS M φ β := by
  have main : ∀ β : Ordinal.{0}, ∀ α ≤ β, stageS M φ α ⊆ stageS M φ β := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hlim
      · intro α hα
        have h0 : α = 0 := le_antisymm hα zero_le
        rw [h0]
      · rw [Order.succ_eq_add_one]
        have hδ_sub : stageS M φ δ ⊆ stageS M φ (δ + 1) := by
          rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨γ, rfl⟩ | hδlim
          · rw [stageS_zero]
            exact Set.empty_subset _
          · rw [Order.succ_eq_add_one, stageS_succ, stageS_succ]
            intro x hx
            have hS : stageS M φ γ ⊆ stageS M φ (γ + 1) :=
              ih (γ + 1) (Order.lt_succ (γ + 1)) γ (Order.le_succ γ)
            have hR : ∀ a b, stageR M φ γ a b → stageR M φ (γ + 1) a b :=
              fun a b => stageR_mono M φ (Order.le_succ γ)
            exact eval_mono M (stageInterp_mono hS hR) (fun _ => x) φ hx
          · rw [stageS_limit M φ hδlim, stageS_succ]
            intro x hx
            simp only [Set.mem_iUnion] at hx
            rcases hx with ⟨γ, hγδ, hxγ⟩
            have hγ1 : γ + 1 < δ := hδlim.add_one_lt hγδ
            have hxγ1 : x ∈ stageS M φ (γ + 1) :=
              ih (γ + 1) (lt_trans hγ1 (Order.lt_succ δ)) γ (Order.le_succ γ) hxγ
            rw [stageS_succ] at hxγ1
            have hS : stageS M φ γ ⊆ stageS M φ δ :=
              ih δ (Order.lt_succ δ) γ hγδ.le
            have hR : ∀ a b, stageR M φ γ a b → stageR M φ δ a b :=
              fun a b => stageR_mono M φ hγδ.le
            exact eval_mono M (stageInterp_mono hS hR) (fun _ => x) φ hxγ1
        intro α hα
        rcases eq_or_lt_of_le hα with rfl | hlt
        · exact Set.Subset.rfl
        · have hαδ : α ≤ δ := Order.le_of_lt_add_one hlt
          exact (ih δ (Order.lt_succ δ) α hαδ).trans hδ_sub
      · intro α hα
        rcases eq_or_lt_of_le hα with rfl | hlt
        · exact Set.Subset.rfl
        · rw [stageS_limit M φ hlim]
          intro x hx
          simp only [Set.mem_iUnion]
          exact ⟨α, hlt, hx⟩
  intro α β hαβ
  exact main β α hαβ

lemma stageS_eq_of_succ_eq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {α : Ordinal.{0}}
    (hstab : stageS M φ (α + 1) = stageS M φ α) :
    ∀ β : Ordinal.{0}, α ≤ β → stageS M φ β = stageS M φ α := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hαβ
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hlim
      · exact (not_lt_of_ge zero_le hlt).elim
      · rw [Order.succ_eq_add_one] at hlt ⊢
        have hαδ : α ≤ δ := Order.le_of_lt_add_one hlt
        have hSδ : stageS M φ δ = stageS M φ α := ih δ (Order.lt_succ δ) hαδ
        have hRδ : ∀ x y, stageR M φ δ x y ↔ stageR M φ α x y := by
          intro x y
          constructor
          · rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
            have hjα : j ≤ α := by
              by_contra h
              have hlt' : α < j := lt_of_not_ge h
              have hyα : y ∈ stageS M φ α := by
                have hj_eq : stageS M φ j = stageS M φ α :=
                  ih j (lt_of_le_of_lt hj (Order.lt_succ δ)) hlt'.le
                rwa [← hj_eq]
              exact hmin α hlt' hyα
            exact ⟨ι, j, hι, hjα, hx, hy, hmin⟩
          · exact stageR_mono M φ hαδ
        rw [← hstab, stageS_succ, stageS_succ]
        ext x
        simp only [Set.mem_ofPred_eq]
        apply eval_congr
        intro p v
        match p with
        | ⟨0, _⟩ => simp [stageInterp, hSδ]
        | ⟨1, _⟩ => simp [stageInterp, hRδ]
      · apply Set.Subset.antisymm
        · rw [stageS_limit M φ hlim]
          intro x hx
          simp only [Set.mem_iUnion] at hx
          rcases hx with ⟨γ, hγβ, hxγ⟩
          rcases le_total γ α with hγα | hαγ
          · exact stageS_mono M φ hγα hxγ
          · rw [ih γ hγβ hαγ] at hxγ
            exact hxγ
        · exact stageS_mono M φ hlt.le

lemma exists_closure_ordinal {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) :
    ∃ Γ : Ordinal.{0}, ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ := by
  by_contra hno
  have hstrict : ∀ α : Ordinal.{0}, ∃ x : M.carrier, x ∈ stageS M φ (α + 1) ∧ x ∉ stageS M φ α := by
    intro α
    have hne : stageS M φ (α + 1) ≠ stageS M φ α := by
      intro heq
      exact hno ⟨α, stageS_eq_of_succ_eq M φ heq⟩
    have hsub : stageS M φ α ⊆ stageS M φ (α + 1) := stageS_mono M φ (Order.le_succ α)
    by_contra hall
    exact hne (Set.Subset.antisymm (fun x hx => by_contra fun hx' => hall ⟨x, hx, hx'⟩) hsub)
  classical
  let f : Ordinal.{0} → M.carrier := fun α => Classical.choose (hstrict α)
  have hf_mem : ∀ α, f α ∈ stageS M φ (α + 1) := fun α => (Classical.choose_spec (hstrict α)).1
  have hf_not : ∀ α, f α ∉ stageS M φ α := fun α => (Classical.choose_spec (hstrict α)).2
  have hf_inj : Function.Injective f := by
    intro α β hαβ
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exfalso
      have h1 : α + 1 ≤ β := Order.add_one_le_of_lt hlt
      have hmem : f α ∈ stageS M φ β := stageS_mono M φ h1 (hf_mem α)
      rw [hαβ] at hmem
      exact hf_not β hmem
    · rfl
    · exfalso
      have h1 : β + 1 ≤ α := Order.add_one_le_of_lt hgt
      have hmem : f β ∈ stageS M φ α := stageS_mono M φ h1 (hf_mem β)
      rw [← hαβ] at hmem
      exact hf_not α hmem
  let c : Cardinal.{0} := Order.succ (Cardinal.mk M.carrier)
  let g : c.ord.ToType → M.carrier := fun i => f (Ordinal.typein (α := c.ord.ToType) (· < ·) i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have htype : Ordinal.typein (α := c.ord.ToType) (· < ·) i =
        Ordinal.typein (α := c.ord.ToType) (· < ·) j := hf_inj hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have : Ordinal.typein (α := c.ord.ToType) (· < ·) i <
          Ordinal.typein (α := c.ord.ToType) (· < ·) j :=
        (Ordinal.typein_lt_typein (· < ·)).mpr hlt
      exact (ne_of_lt this) htype
    · rfl
    · exfalso
      have : Ordinal.typein (α := c.ord.ToType) (· < ·) j <
          Ordinal.typein (α := c.ord.ToType) (· < ·) i :=
        (Ordinal.typein_lt_typein (· < ·)).mpr hgt
      exact (ne_of_lt this) htype.symm
  have hle : Cardinal.mk c.ord.ToType ≤ Cardinal.mk M.carrier := Cardinal.mk_le_of_injective hg_inj
  rw [Cardinal.mk_ord_toType] at hle
  exact not_lt_of_ge hle (Order.lt_succ (Cardinal.mk M.carrier))

lemma exists_least_closure_ordinal {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) :
    ∃ Γ : Ordinal.{0},
      (∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) ∧
      (∀ Γ' < Γ, ∃ α : Ordinal.{0}, Γ' ≤ α ∧ stageS M φ α ≠ stageS M φ Γ') := by
  let P : Ordinal.{0} → Prop := fun Γ => ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ
  have hne : ∃ Γ, P Γ := exists_closure_ordinal M φ
  refine ⟨WellFounded.min wellFounded_lt {Γ | P Γ} hne, ?_, ?_⟩
  · exact WellFounded.min_mem wellFounded_lt {Γ | P Γ} hne
  · intro Γ' hlt
    have hnot : ¬ P Γ' := WellFounded.notMem_of_lt_min hlt
    simpa [P] using hnot

/-! ### Part 2: Syntactic formula combinators -/

def liftRen {m m' : ℕ} (f : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) :=
  Fin.cons 0 (fun i => (f i).succ)

def PosFormula.rename {L : RelSignature} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ {m m' : ℕ}, (Fin m → Fin m') → PosFormula L ar m → PosFormula L ar m'
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .neq i j => .neq (f i) (f j)
  | _, _, f, .rel r args => .rel r (fun t => f (args t))
  | _, _, f, .notRel r args => .notRel r (fun t => f (args t))
  | _, _, f, .posRel p args => .posRel p (fun t => f (args t))
  | _, _, f, .and φ₁ φ₂ => .and (PosFormula.rename f φ₁) (PosFormula.rename f φ₂)
  | _, _, f, .or φ₁ φ₂ => .or (PosFormula.rename f φ₁) (PosFormula.rename f φ₂)
  | _, _, f, .all φ => .all (PosFormula.rename (liftRen f) φ)
  | _, _, f, .ex φ => .ex (PosFormula.rename (liftRen f) φ)

lemma cons_comp_liftRen {A : Type} {m m' : ℕ} (f : Fin m → Fin m') (a : A)
    (env : Fin m' → A) :
    (fun i : Fin (m + 1) => (Fin.cons a env : Fin (m' + 1) → A) (liftRen f i)) =
      Fin.cons a (fun j => env (f j)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma eval_rename {L : RelSignature} (M : RelStructure L) {k : ℕ} {ar : Fin k → ℕ}
    (P : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop) :
    ∀ {m m' : ℕ} (f : Fin m → Fin m') (env : Fin m' → M.carrier) (φ : PosFormula L ar m),
      PosFormula.eval M P env (PosFormula.rename f φ) ↔
        PosFormula.eval M P (fun i => env (f i)) φ
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .neq _ _ => Iff.rfl
  | _, _, _, _, .rel _ _ => Iff.rfl
  | _, _, _, _, .notRel _ _ => Iff.rfl
  | _, _, _, _, .posRel _ _ => Iff.rfl
  | _, _, f, env, .and φ₁ φ₂ =>
      and_congr (eval_rename M P f env φ₁) (eval_rename M P f env φ₂)
  | _, _, f, env, .or φ₁ φ₂ =>
      or_congr (eval_rename M P f env φ₁) (eval_rename M P f env φ₂)
  | _, _, f, env, .all φ => by
      simp only [PosFormula.rename, PosFormula.eval]
      refine forall_congr' fun a => ?_
      rw [eval_rename M P (liftRen f) (Fin.cons a env) φ, cons_comp_liftRen]
  | _, _, f, env, .ex φ => by
      simp only [PosFormula.rename, PosFormula.eval]
      refine exists_congr fun a => ?_
      rw [eval_rename M P (liftRen f) (Fin.cons a env) φ, cons_comp_liftRen]

def PosFormula.dual {L : RelSignature} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ {m : ℕ}, PosFormula L ar m → PosFormula L ar m
  | _, .eq i j => .neq i j
  | _, .neq i j => .eq i j
  | _, .rel r args => .notRel r args
  | _, .notRel r args => .rel r args
  | _, .posRel p args => .posRel p args
  | _, .and φ₁ φ₂ => .or (PosFormula.dual φ₁) (PosFormula.dual φ₂)
  | _, .or φ₁ φ₂ => .and (PosFormula.dual φ₁) (PosFormula.dual φ₂)
  | _, .all φ => .ex (PosFormula.dual φ)
  | _, .ex φ => .all (PosFormula.dual φ)

lemma eval_dual {L : RelSignature} (M : RelStructure L) {k : ℕ} {ar : Fin k → ℕ}
    (P : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop) :
    ∀ {m : ℕ} (env : Fin m → M.carrier) (φ : PosFormula L ar m),
      PosFormula.eval M P env (PosFormula.dual φ) ↔
        ¬ PosFormula.eval M (fun p v => ¬ P p v) env φ
  | _, _, .eq _ _ => Iff.rfl
  | _, _, .neq _ _ => not_not.symm
  | _, _, .rel _ _ => Iff.rfl
  | _, _, .notRel _ _ => not_not.symm
  | _, _, .posRel _ _ => not_not.symm
  | _, env, .and φ₁ φ₂ => by
      simp only [PosFormula.dual, PosFormula.eval, eval_dual M P env φ₁, eval_dual M P env φ₂]
      exact not_and_or.symm
  | _, env, .or φ₁ φ₂ => by
      simp only [PosFormula.dual, PosFormula.eval, eval_dual M P env φ₁, eval_dual M P env φ₂]
      exact not_or.symm
  | _, env, .all φ => by
      simp only [PosFormula.dual, PosFormula.eval]
      simp_rw [eval_dual M P _ φ]
      exact not_forall.symm
  | _, env, .ex φ => by
      simp only [PosFormula.dual, PosFormula.eval]
      simp_rw [eval_dual M P _ φ]
      exact not_exists.symm

def pairFin {m : ℕ} (a b : Fin m) : Fin 2 → Fin m
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

lemma comp_pairFin {A : Type} {m : ℕ} (env : Fin m → A) (a b : Fin m) :
    (fun i => env (pairFin a b i)) = pairEnv (env a) (env b) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

def substStage {L : RelSignature}
    (fS : ∀ {m : ℕ}, Fin m → Fin m → PosFormula L binArity m)
    (fR : ∀ {m : ℕ}, Fin m → Fin m → Fin m → PosFormula L binArity m) :
    ∀ {m : ℕ}, Fin m → PosFormula L stageArity m → PosFormula L binArity m
  | _, _, .eq i j => .eq i j
  | _, _, .neq i j => .neq i j
  | _, _, .rel r args => .rel r args
  | _, _, .notRel r args => .notRel r args
  | _, p, .posRel ⟨0, _⟩ args => fS p (args ⟨0, Nat.zero_lt_one⟩)
  | _, p, .posRel ⟨1, _⟩ args => fR p (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩)
  | _, p, .and φ₁ φ₂ => .and (substStage fS fR p φ₁) (substStage fS fR p φ₂)
  | _, p, .or φ₁ φ₂ => .or (substStage fS fR p φ₁) (substStage fS fR p φ₂)
  | _, p, .all φ => .all (substStage fS fR p.succ φ)
  | _, p, .ex φ => .ex (substStage fS fR p.succ φ)

lemma eval_substStage {L : RelSignature} (M : RelStructure L)
    (Q : M.carrier → M.carrier → Prop)
    (fS : ∀ {m : ℕ}, Fin m → Fin m → PosFormula L binArity m)
    (fR : ∀ {m : ℕ}, Fin m → Fin m → Fin m → PosFormula L binArity m)
    (semS : M.carrier → M.carrier → Prop)
    (semR : M.carrier → M.carrier → M.carrier → Prop)
    (hS : ∀ {m : ℕ} (env : Fin m → M.carrier) (p a : Fin m),
      PosFormula.eval M (binInterp Q) env (fS p a) ↔ semS (env p) (env a))
    (hR : ∀ {m : ℕ} (env : Fin m → M.carrier) (p a b : Fin m),
      PosFormula.eval M (binInterp Q) env (fR p a b) ↔ semR (env p) (env a) (env b)) :
    ∀ {m : ℕ} (env : Fin m → M.carrier) (p : Fin m) (θ : PosFormula L stageArity m),
      PosFormula.eval M (binInterp Q) env (substStage fS fR p θ) ↔
        PosFormula.eval M (stageInterp {a | semS (env p) a} (semR (env p))) env θ
  | _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, .neq _ _ => Iff.rfl
  | _, _, _, .rel _ _ => Iff.rfl
  | _, _, _, .notRel _ _ => Iff.rfl
  | _, env, p, .posRel ⟨0, _⟩ args => by
      simp only [substStage, PosFormula.eval, stageInterp, Set.mem_ofPred_eq]
      exact hS env p (args ⟨0, Nat.zero_lt_one⟩)
  | _, env, p, .posRel ⟨1, _⟩ args => by
      simp only [substStage, PosFormula.eval, stageInterp]
      exact hR env p (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩)
  | _, env, p, .and θ₁ θ₂ =>
      and_congr (eval_substStage M Q fS fR semS semR hS hR env p θ₁)
                (eval_substStage M Q fS fR semS semR hS hR env p θ₂)
  | _, env, p, .or θ₁ θ₂ =>
      or_congr (eval_substStage M Q fS fR semS semR hS hR env p θ₁)
               (eval_substStage M Q fS fR semS semR hS hR env p θ₂)
  | _, env, p, .all θ => by
      simp only [substStage, PosFormula.eval]
      refine forall_congr' fun c => ?_
      have h := eval_substStage M Q fS fR semS semR hS hR (Fin.cons c env) p.succ θ
      simpa only [Fin.cons_succ] using h
  | _, env, p, .ex θ => by
      simp only [substStage, PosFormula.eval]
      refine exists_congr fun c => ?_
      have h := eval_substStage M Q fS fR semS semR hS hR (Fin.cons c env) p.succ θ
      simpa only [Fin.cons_succ] using h

/-- Uniform formula `χ(u, y, Q) := Q(u, u) ∧ φ̌(y, S := Q(u, ·), R := (a, b) ↦ Q(b, a) ∨ Q(u, b))`. -/
def chiFormula {L : RelSignature} (φ : PosFormula L stageArity 1) :
    PosFormula L binArity 2 :=
  let fS : ∀ {m : ℕ}, Fin m → Fin m → PosFormula L binArity m :=
    fun p a => PosFormula.posRel (0 : Fin 1) (pairFin p a)
  let fR : ∀ {m : ℕ}, Fin m → Fin m → Fin m → PosFormula L binArity m :=
    fun p a b =>
      PosFormula.or (PosFormula.posRel (0 : Fin 1) (pairFin b a))
                    (PosFormula.posRel (0 : Fin 1) (pairFin p b))
  PosFormula.and
    (PosFormula.posRel (0 : Fin 1) (pairFin (0 : Fin 2) (0 : Fin 2)))
    (substStage fS fR (0 : Fin 2) (PosFormula.rename (fun _ => (1 : Fin 2)) (PosFormula.dual φ)))

/-- Uniform formula `ψ(x, y, Q) := φ(x, S := a ↦ χ(a, y, Q), R := (a, b) ↦ χ(a, b, Q) ∧ χ(b, y, Q))`. -/
def psiFormula {L : RelSignature} (φ : PosFormula L stageArity 1) :
    PosFormula L binArity 2 :=
  let χ := chiFormula φ
  let fS : ∀ {m : ℕ}, Fin m → Fin m → PosFormula L binArity m :=
    fun p a => PosFormula.rename (pairFin a p) χ
  let fR : ∀ {m : ℕ}, Fin m → Fin m → Fin m → PosFormula L binArity m :=
    fun p a b =>
      PosFormula.and (PosFormula.rename (pairFin a b) χ)
                     (PosFormula.rename (pairFin b p) χ)
  substStage fS fR (1 : Fin 2) (PosFormula.rename (fun _ => (0 : Fin 2)) φ)

lemma eval_chiFormula {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Q : M.carrier → M.carrier → Prop) (u y : M.carrier) :
    PosFormula.eval M (binInterp Q) (pairEnv u y) (chiFormula φ) ↔
      Q u u ∧
        PosFormula.eval M
          (stageInterp {a | Q u a} (fun a b => Q b a ∨ Q u b))
          (fun _ => y) (PosFormula.dual φ) := by
  unfold chiFormula
  simp only [PosFormula.eval]
  refine and_congr ?_ ?_
  · rfl
  · rw [eval_substStage M Q _ _ (fun p a => Q p a) (fun p a b => Q b a ∨ Q p b)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)]
    rw [eval_rename]
    rfl

lemma eval_psiFormula {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Q : M.carrier → M.carrier → Prop) (x y : M.carrier) :
    PosFormula.eval M (binInterp Q) (pairEnv x y) (psiFormula φ) ↔
      PosFormula.eval M
        (stageInterp
          {a | PosFormula.eval M (binInterp Q) (pairEnv a y) (chiFormula φ)}
          (fun a b =>
            PosFormula.eval M (binInterp Q) (pairEnv a b) (chiFormula φ) ∧
            PosFormula.eval M (binInterp Q) (pairEnv b y) (chiFormula φ)))
        (fun _ => x) φ := by
  unfold psiFormula
  rw [eval_substStage M Q _ _
    (fun p a => PosFormula.eval M (binInterp Q) (pairEnv a p) (chiFormula φ))
    (fun p a b =>
      PosFormula.eval M (binInterp Q) (pairEnv a b) (chiFormula φ) ∧
      PosFormula.eval M (binInterp Q) (pairEnv b p) (chiFormula φ))
    (fun env p a => by rw [eval_rename, comp_pairFin])
    (fun env p a b => by
      simp only [PosFormula.eval]
      rw [eval_rename, eval_rename, comp_pairFin, comp_pairFin])]
  rw [eval_rename]
  rfl

/-! ### Part 3: Stage comparison relations `leStar` and `ltStar` -/

section FixedStructure

variable {L : RelSignature} (M : RelStructure L) (φ : PosFormula L stageArity 1)
variable (Γ : Ordinal.{0})

/-- The least ordinal stage at which `x` enters `stageS M φ`, defined for `x ∈ stageS M φ Γ`. -/
noncomputable def rank {x : M.carrier} (hx : x ∈ stageS M φ Γ) : Ordinal.{0} :=
  WellFounded.min wellFounded_lt {α : Ordinal.{0} | x ∈ stageS M φ α} ⟨Γ, hx⟩

lemma mem_stageS_rank {x : M.carrier} (hx : x ∈ stageS M φ Γ) :
    x ∈ stageS M φ (rank M φ Γ hx) :=
  WellFounded.min_mem wellFounded_lt {α : Ordinal.{0} | x ∈ stageS M φ α} ⟨Γ, hx⟩

lemma not_mem_stageS_lt_rank {x : M.carrier} (hx : x ∈ stageS M φ Γ)
    {β : Ordinal.{0}} (hβ : β < rank M φ Γ hx) :
    x ∉ stageS M φ β :=
  WellFounded.notMem_of_lt_min (s := {α : Ordinal.{0} | x ∈ stageS M φ α}) hβ

lemma rank_le_of_mem {x : M.carrier} (hx : x ∈ stageS M φ Γ)
    {α : Ordinal.{0}} (hα : x ∈ stageS M φ α) :
    rank M φ Γ hx ≤ α :=
  le_of_not_gt fun hlt => not_mem_stageS_lt_rank M φ Γ hx hlt hα

lemma rank_le_closure {x : M.carrier} (hx : x ∈ stageS M φ Γ) :
    rank M φ Γ hx ≤ Γ :=
  rank_le_of_mem M φ Γ hx hx

lemma rank_is_succ {x : M.carrier} (hx : x ∈ stageS M φ Γ) :
    ∃ γ : Ordinal.{0}, rank M φ Γ hx = γ + 1 := by
  have hmem := mem_stageS_rank M φ Γ hx
  rcases Ordinal.zero_or_succ_or_isSuccLimit (rank M φ Γ hx) with h0 | ⟨γ, hγ⟩ | hlim
  · rw [h0, stageS_zero] at hmem
    exact hmem.elim
  · rw [Order.succ_eq_add_one] at hγ
    exact ⟨γ, hγ.symm⟩
  · rw [stageS_limit M φ hlim] at hmem
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨β, hβ, hxβ⟩
    exact (not_mem_stageS_lt_rank M φ Γ hx hβ hxβ).elim

lemma mem_stageS_iff_rank_le (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (α : Ordinal.{0}) (x : M.carrier) :
    x ∈ stageS M φ α ↔ ∃ hx : x ∈ stageS M φ Γ, rank M φ Γ hx ≤ α := by
  constructor
  · intro hα
    have hxΓ : x ∈ stageS M φ Γ := by
      have h1 : x ∈ stageS M φ (max α Γ) := stageS_mono M φ (le_max_left α Γ) hα
      rwa [hΓ (max α Γ) (le_max_right α Γ)] at h1
    exact ⟨hxΓ, rank_le_of_mem M φ Γ hxΓ hα⟩
  · rintro ⟨hxΓ, hle⟩
    exact stageS_mono M φ hle (mem_stageS_rank M φ Γ hxΓ)

lemma stageR_iff_rank (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (α : Ordinal.{0}) (x y : M.carrier) :
    stageR M φ α x y ↔
      ∃ (hx : x ∈ stageS M φ Γ) (hy : y ∈ stageS M φ Γ),
        rank M φ Γ hx < rank M φ Γ hy ∧ rank M φ Γ hy ≤ α := by
  constructor
  · rintro ⟨ι, j, hι, hj, hxι, hyj, hmin⟩
    have ⟨hxΓ, hrx⟩ := (mem_stageS_iff_rank_le M φ Γ hΓ ι x).mp hxι
    have ⟨hyΓ, hry⟩ := (mem_stageS_iff_rank_le M φ Γ hΓ j y).mp hyj
    have hj_eq : rank M φ Γ hyΓ = j :=
      le_antisymm hry (le_of_not_gt fun hlt => hmin (rank M φ Γ hyΓ) hlt (mem_stageS_rank M φ Γ hyΓ))
    refine ⟨hxΓ, hyΓ, ?_, ?_⟩
    · rw [hj_eq]
      exact lt_of_le_of_lt hrx hι
    · rwa [hj_eq]
  · rintro ⟨hxΓ, hyΓ, hlt, hle⟩
    exact ⟨rank M φ Γ hxΓ, rank M φ Γ hyΓ, hlt, hle,
      mem_stageS_rank M φ Γ hxΓ, mem_stageS_rank M φ Γ hyΓ,
      fun l hl => not_mem_stageS_lt_rank M φ Γ hyΓ hl⟩

/-- Weak stage comparison relation: `x ∈ S^Γ` and either `y ∉ S^Γ` or `|x| ≤ |y|`. -/
def leStar (x y : M.carrier) : Prop :=
  ∃ hx : x ∈ stageS M φ Γ, ∀ hy : y ∈ stageS M φ Γ, rank M φ Γ hx ≤ rank M φ Γ hy

/-- Strict stage comparison relation: `x ∈ S^Γ` and either `y ∉ S^Γ` or `|x| < |y|`. -/
def ltStar (x y : M.carrier) : Prop :=
  ∃ hx : x ∈ stageS M φ Γ, ∀ hy : y ∈ stageS M φ Γ, rank M φ Γ hx < rank M φ Γ hy

lemma leStar_self_iff (x : M.carrier) :
    leStar M φ Γ x x ↔ x ∈ stageS M φ Γ :=
  ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, fun _ => le_rfl⟩⟩

lemma stageR_closure_iff (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (x y : M.carrier) :
    stageR M φ Γ x y ↔ ltStar M φ Γ x y ∧ leStar M φ Γ y y := by
  rw [stageR_iff_rank M φ Γ hΓ Γ x y, leStar_self_iff]
  constructor
  · rintro ⟨hx, hy, hlt, _⟩
    exact ⟨⟨hx, fun _ => hlt⟩, hy⟩
  · rintro ⟨⟨hx, hlt⟩, hy⟩
    exact ⟨hx, hy, hlt hy, rank_le_closure M φ Γ hy⟩

lemma not_leStar_iff_mem_pred (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    {u : M.carrier} (hu : u ∈ stageS M φ Γ) {γ : Ordinal.{0}} (hγ : rank M φ Γ hu = γ + 1)
    (a : M.carrier) :
    ¬ leStar M φ Γ u a ↔ a ∈ stageS M φ γ := by
  rw [mem_stageS_iff_rank_le M φ Γ hΓ γ a]
  constructor
  · intro hnot
    have ha : a ∈ stageS M φ Γ := by
      by_contra hna
      exact hnot ⟨hu, fun ha' => (hna ha').elim⟩
    refine ⟨ha, ?_⟩
    have hlt : rank M φ Γ ha < rank M φ Γ hu := by
      by_contra hle
      exact hnot ⟨hu, fun _ => not_lt.mp hle⟩
    rw [hγ] at hlt
    exact Order.le_of_lt_add_one hlt
  · rintro ⟨ha, hle⟩ ⟨_, hru⟩
    have h1 := hru ha
    rw [hγ] at h1
    exact not_lt_of_ge hle (lt_of_lt_of_le (Order.lt_succ γ) h1)

lemma not_or_leStar_iff_stageR_pred (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    {u : M.carrier} (hu : u ∈ stageS M φ Γ) {γ : Ordinal.{0}} (hγ : rank M φ Γ hu = γ + 1)
    (a b : M.carrier) :
    ¬ (leStar M φ Γ b a ∨ leStar M φ Γ u b) ↔ stageR M φ γ a b := by
  rw [not_or, not_leStar_iff_mem_pred M φ Γ hΓ hu hγ b,
      stageR_iff_rank M φ Γ hΓ γ a b, mem_stageS_iff_rank_le M φ Γ hΓ γ b]
  constructor
  · rintro ⟨hba, hb, hrb⟩
    have ha : a ∈ stageS M φ Γ := by
      by_contra hna
      exact hba ⟨hb, fun ha' => (hna ha').elim⟩
    have hlt : rank M φ Γ ha < rank M φ Γ hb := by
      by_contra hle
      exact hba ⟨hb, fun _ => not_lt.mp hle⟩
    exact ⟨ha, hb, hlt, hrb⟩
  · rintro ⟨ha, hb, hlt, hrb⟩
    refine ⟨?_, hb, hrb⟩
    rintro ⟨_, hba⟩
    exact not_lt_of_ge (hba ha) hlt

lemma chi_leStar_iff (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (u y : M.carrier) :
    PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv u y) (chiFormula φ) ↔
      ltStar M φ Γ u y := by
  rw [eval_chiFormula, leStar_self_iff]
  constructor
  · rintro ⟨hu, hdual⟩
    rcases rank_is_succ M φ Γ hu with ⟨γ, hγ⟩
    rw [eval_dual] at hdual
    have hnot : ¬ PosFormula.eval M (stageInterp (stageS M φ γ) (stageR M φ γ)) (fun _ => y) φ := by
      intro heval
      apply hdual
      refine (eval_congr M ?_ (fun _ => y) φ).mpr heval
      intro p v
      match p with
      | ⟨0, _⟩ =>
        simp only [stageInterp, Set.mem_ofPred_eq]
        exact not_leStar_iff_mem_pred M φ Γ hΓ hu hγ (v ⟨0, Nat.zero_lt_one⟩)
      | ⟨1, _⟩ =>
        simp only [stageInterp]
        exact not_or_leStar_iff_stageR_pred M φ Γ hΓ hu hγ
          (v ⟨0, Nat.zero_lt_two⟩) (v ⟨1, Nat.one_lt_two⟩)
    have hynot : y ∉ stageS M φ (γ + 1) := by
      rw [stageS_succ]
      exact hnot
    refine ⟨hu, fun hy => ?_⟩
    by_contra hle
    have hle' : rank M φ Γ hy ≤ γ + 1 := by
      rw [← hγ]
      exact not_lt.mp hle
    exact hynot ((mem_stageS_iff_rank_le M φ Γ hΓ (γ + 1) y).mpr ⟨hy, hle'⟩)
  · rintro ⟨hu, hlt⟩
    refine ⟨hu, ?_⟩
    rcases rank_is_succ M φ Γ hu with ⟨γ, hγ⟩
    rw [eval_dual]
    intro heval
    have heval' : PosFormula.eval M (stageInterp (stageS M φ γ) (stageR M φ γ)) (fun _ => y) φ := by
      refine (eval_congr M ?_ (fun _ => y) φ).mp heval
      intro p v
      match p with
      | ⟨0, _⟩ =>
        simp only [stageInterp, Set.mem_ofPred_eq]
        exact not_leStar_iff_mem_pred M φ Γ hΓ hu hγ (v ⟨0, Nat.zero_lt_one⟩)
      | ⟨1, _⟩ =>
        simp only [stageInterp]
        exact not_or_leStar_iff_stageR_pred M φ Γ hΓ hu hγ
          (v ⟨0, Nat.zero_lt_two⟩) (v ⟨1, Nat.one_lt_two⟩)
    have hy1 : y ∈ stageS M φ (γ + 1) := by
      rw [stageS_succ]
      exact heval'
    rcases (mem_stageS_iff_rank_le M φ Γ hΓ (γ + 1) y).mp hy1 with ⟨hy, hry⟩
    rw [← hγ] at hry
    exact not_lt_of_ge hry (hlt hy)

lemma psi_leStar_iff (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (x y : M.carrier) :
    PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv x y) (psiFormula φ) ↔
      leStar M φ Γ x y := by
  rw [eval_psiFormula]
  by_cases hy : y ∈ stageS M φ Γ
  · rcases rank_is_succ M φ Γ hy with ⟨δ, hδ⟩
    have hcongr :
        PosFormula.eval M
          (stageInterp
            {a | PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv a y) (chiFormula φ)}
            (fun a b =>
              PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv a b) (chiFormula φ) ∧
              PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv b y) (chiFormula φ)))
          (fun _ => x) φ ↔
        PosFormula.eval M (stageInterp (stageS M φ δ) (stageR M φ δ)) (fun _ => x) φ := by
      apply eval_congr
      intro p v
      match p with
      | ⟨0, _⟩ =>
        simp only [stageInterp, Set.mem_ofPred_eq, chi_leStar_iff M φ Γ hΓ,
          mem_stageS_iff_rank_le M φ Γ hΓ δ]
        constructor
        · rintro ⟨ha, hlt⟩
          have h1 := hlt hy
          rw [hδ] at h1
          exact ⟨ha, Order.le_of_lt_add_one h1⟩
        · rintro ⟨ha, hle⟩
          refine ⟨ha, fun _ => ?_⟩
          rw [hδ]
          exact lt_of_le_of_lt hle (Order.lt_succ δ)
      | ⟨1, _⟩ =>
        simp only [stageInterp, chi_leStar_iff M φ Γ hΓ, stageR_iff_rank M φ Γ hΓ δ]
        constructor
        · rintro ⟨⟨ha, hab⟩, ⟨hb, hby⟩⟩
          have h1 := hby hy
          rw [hδ] at h1
          exact ⟨ha, hb, hab hb, Order.le_of_lt_add_one h1⟩
        · rintro ⟨ha, hb, hlt, hrb⟩
          refine ⟨⟨ha, fun _ => hlt⟩, ⟨hb, fun _ => ?_⟩⟩
          rw [hδ]
          exact lt_of_le_of_lt hrb (Order.lt_succ δ)
    rw [hcongr]
    have hxmem : x ∈ stageS M φ (δ + 1) ↔ leStar M φ Γ x y := by
      rw [mem_stageS_iff_rank_le M φ Γ hΓ (δ + 1) x, ← hδ]
      exact ⟨fun ⟨hx, hle⟩ => ⟨hx, fun _ => hle⟩, fun ⟨hx, hle⟩ => ⟨hx, hle hy⟩⟩
    rw [← hxmem, stageS_succ]
    rfl
  · have hcongr :
        PosFormula.eval M
          (stageInterp
            {a | PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv a y) (chiFormula φ)}
            (fun a b =>
              PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv a b) (chiFormula φ) ∧
              PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv b y) (chiFormula φ)))
          (fun _ => x) φ ↔
        PosFormula.eval M (stageInterp (stageS M φ Γ) (stageR M φ Γ)) (fun _ => x) φ := by
      apply eval_congr
      intro p v
      match p with
      | ⟨0, _⟩ =>
        simp only [stageInterp, Set.mem_ofPred_eq, chi_leStar_iff M φ Γ hΓ]
        exact ⟨fun ⟨ha, _⟩ => ha, fun ha => ⟨ha, fun hy' => (hy hy').elim⟩⟩
      | ⟨1, _⟩ =>
        simp only [stageInterp, chi_leStar_iff M φ Γ hΓ, stageR_iff_rank M φ Γ hΓ Γ]
        constructor
        · rintro ⟨⟨ha, hab⟩, ⟨hb, _⟩⟩
          exact ⟨ha, hb, hab hb, rank_le_closure M φ Γ hb⟩
        · rintro ⟨ha, hb, hlt, _⟩
          exact ⟨⟨ha, fun _ => hlt⟩, ⟨hb, fun hy' => (hy hy').elim⟩⟩
    rw [hcongr]
    have hxmem : x ∈ stageS M φ (Γ + 1) ↔ leStar M φ Γ x y := by
      rw [hΓ (Γ + 1) (Order.le_succ Γ)]
      exact ⟨fun hx => ⟨hx, fun hy' => (hy hy').elim⟩, fun ⟨hx, _⟩ => hx⟩
    rw [← hxmem, stageS_succ]
    rfl

lemma leStar_minimal (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (Q : M.carrier → M.carrier → Prop)
    (hQ : ∀ x y : M.carrier,
      PosFormula.eval M (binInterp Q) (pairEnv x y) (psiFormula φ) → Q x y) :
    ∀ x y : M.carrier, leStar M φ Γ x y → Q x y := by
  have hind : ∀ α : Ordinal.{0},
      ∀ (x : M.carrier) (hx : x ∈ stageS M φ Γ),
        rank M φ Γ hx = α → ∀ y : M.carrier, leStar M φ Γ x y → Q x y := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro x hx hrx y hle
      have hQ_below : ∀ (u : M.carrier) (hu : u ∈ stageS M φ Γ),
          rank M φ Γ hu < α → ∀ v : M.carrier, leStar M φ Γ u v → Q u v :=
        fun u hu hlt v huv => ih (rank M φ Γ hu) hlt u hu rfl v huv
      have hchi_below : ∀ (u : M.carrier) (hu : u ∈ stageS M φ Γ),
          rank M φ Γ hu < α → ∀ v : M.carrier, ltStar M φ Γ u v →
            PosFormula.eval M (binInterp Q) (pairEnv u v) (chiFormula φ) := by
        intro u hu hlt v huv
        have hchiStar : PosFormula.eval M (binInterp (leStar M φ Γ)) (pairEnv u v) (chiFormula φ) :=
          (chi_leStar_iff M φ Γ hΓ u v).mpr huv
        rw [eval_chiFormula] at hchiStar ⊢
        refine ⟨hQ_below u hu hlt u hchiStar.1, ?_⟩
        refine eval_mono M ?_ (fun _ => v) (PosFormula.dual φ) hchiStar.2
        intro p w hw
        match p with
        | ⟨0, _⟩ =>
          simp only [stageInterp, Set.mem_ofPred_eq] at hw ⊢
          exact hQ_below u hu hlt _ hw
        | ⟨1, _⟩ =>
          simp only [stageInterp] at hw ⊢
          by_cases hub : leStar M φ Γ u (w ⟨1, Nat.one_lt_two⟩)
          · exact Or.inr (hQ_below u hu hlt _ hub)
          · rcases hw with hba | hub'
            · rcases hba with ⟨hb, hba'⟩
              have hrb : rank M φ Γ hb < rank M φ Γ hu := by
                by_contra hnot
                exact hub ⟨hu, fun _ => not_lt.mp hnot⟩
              exact Or.inl (hQ_below _ hb (lt_trans hrb hlt) _ ⟨hb, hba'⟩)
            · exact (hub hub').elim
      rcases rank_is_succ M φ Γ hx with ⟨δ, hδ⟩
      have hαδ : α = δ + 1 := hrx.symm.trans hδ
      have hxδ1 : x ∈ stageS M φ (δ + 1) := by
        rw [← hδ]
        exact mem_stageS_rank M φ Γ hx
      rw [stageS_succ] at hxδ1
      apply hQ x y
      rw [eval_psiFormula]
      refine eval_mono M ?_ (fun _ => x) φ hxδ1
      intro p w hw
      match p with
      | ⟨0, _⟩ =>
        simp only [stageInterp, Set.mem_ofPred_eq] at hw ⊢
        rcases (mem_stageS_iff_rank_le M φ Γ hΓ δ _).mp hw with ⟨ha, hra⟩
        have hra_lt : rank M φ Γ ha < α := by
          rw [hαδ]
          exact lt_of_le_of_lt hra (Order.lt_succ δ)
        have hay : ltStar M φ Γ (w ⟨0, Nat.zero_lt_one⟩) y := by
          refine ⟨ha, fun hy => ?_⟩
          rcases hle with ⟨_, hxy⟩
          have h1 := hxy hy
          rw [hrx] at h1
          exact lt_of_lt_of_le hra_lt h1
        exact hchi_below _ ha hra_lt y hay
      | ⟨1, _⟩ =>
        simp only [stageInterp] at hw ⊢
        rcases (stageR_iff_rank M φ Γ hΓ δ _ _).mp hw with ⟨ha, hb, hab, hrb⟩
        have hrb_lt : rank M φ Γ hb < α := by
          rw [hαδ]
          exact lt_of_le_of_lt hrb (Order.lt_succ δ)
        have hra_lt : rank M φ Γ ha < α := lt_trans hab hrb_lt
        have hab_star : ltStar M φ Γ (w ⟨0, Nat.zero_lt_two⟩) (w ⟨1, Nat.one_lt_two⟩) :=
          ⟨ha, fun _ => hab⟩
        have hby_star : ltStar M φ Γ (w ⟨1, Nat.one_lt_two⟩) y := by
          refine ⟨hb, fun hy => ?_⟩
          rcases hle with ⟨_, hxy⟩
          have h1 := hxy hy
          rw [hrx] at h1
          exact lt_of_lt_of_le hrb_lt h1
        exact ⟨hchi_below _ ha hra_lt _ hab_star, hchi_below _ hb hrb_lt y hby_star⟩
  intro x y hle
  rcases hle with ⟨hx, hxy⟩
  exact hind (rank M φ Γ hx) x hx rfl y ⟨hx, hxy⟩

lemma isBinLfp_leStar (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) :
    IsBinLfp M (psiFormula φ) (leStar M φ Γ) :=
  ⟨fun x y => (psi_leStar_iff M φ Γ hΓ x y).symm, leStar_minimal M φ Γ hΓ⟩

end FixedStructure

end OMA.S_mo_480056_Proof

theorem OMA.solution : type_of% @OMA.S_mo_480056.main := by
  intro L φ
  constructor
  · intro M
    exact ⟨fun α β h => OMA.S_mo_480056_Proof.stageS_mono M φ h,
      fun α β h x y => OMA.S_mo_480056_Proof.stageR_mono M φ h,
      OMA.S_mo_480056_Proof.exists_least_closure_ordinal M φ⟩
  · refine ⟨OMA.S_mo_480056_Proof.psiFormula φ, OMA.S_mo_480056_Proof.chiFormula φ, ?_⟩
    intro M Γ hΓ
    refine ⟨OMA.S_mo_480056_Proof.leStar M φ Γ,
      OMA.S_mo_480056_Proof.isBinLfp_leStar M φ Γ hΓ,
      fun x => (OMA.S_mo_480056_Proof.leStar_self_iff M φ Γ x).symm,
      fun x y => ?_⟩
    rw [OMA.S_mo_480056_Proof.stageR_closure_iff M φ Γ hΓ x y,
        OMA.S_mo_480056_Proof.chi_leStar_iff M φ Γ hΓ x y]
