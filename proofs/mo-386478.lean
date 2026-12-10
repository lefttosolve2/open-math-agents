import OMAStatements.S_mo_386478

namespace OMA.S_mo_386478

/-! ### Part 1: General Structural Laws of `tvStep` and `tvIter` -/

private theorem elemSub_implies_tvSub (S : LogicSys) (L : Fragment S) (p : S.SubPair)
    (hEx : ClosedUnderEx S L) (hInh : Nonempty (S.Elem (S.subA p)))
    (hElem : ElemSub S L p) : TVSub S L p := by
  intro φ hφ hB
  obtain ⟨a₀⟩ := hInh
  obtain ⟨exφ, hexφL, hexφSpec⟩ := hEx φ hφ
  have hBex : S.sat (S.subB p) exφ (S.incl p a₀) := (hexφSpec (S.subB p) (S.incl p a₀)).mpr hB
  have hAex : S.sat (S.subA p) exφ a₀ := (hElem exφ hexφL a₀).mpr hBex
  obtain ⟨a, ha⟩ := (hexφSpec (S.subA p) a₀).mp hAex
  exact ⟨a, (hElem φ hφ a).mp ha⟩

private theorem tvIter_antitone (S : LogicSys) (L : Fragment S) (n : Nat) (φ : S.Form)
    (h : tvIter S L (n + 1) φ) : tvIter S L n φ :=
  h.1

private theorem tvSub_tvIter_mono (S : LogicSys) (L : Fragment S) (n : Nat) (p : S.SubPair)
    (hTV : TVSub S (tvIter S L n) p) : TVSub S (tvIter S L (n + 1)) p :=
  fun φ hφ => hTV φ hφ.1

private theorem tvStep_congr (S : LogicSys) (L₁ L₂ : Fragment S)
    (hEq : ∀ φ : S.Form, L₁ φ ↔ L₂ φ) (φ : S.Form) :
    tvStep S L₁ φ ↔ tvStep S L₂ φ := by
  have hTV : ∀ p : S.SubPair, TVSub S L₁ p ↔ TVSub S L₂ p := by
    intro p
    constructor
    · intro h ψ hψ; exact h ψ ((hEq ψ).mpr hψ)
    · intro h ψ hψ; exact h ψ ((hEq ψ).mp hψ)
  constructor
  · rintro ⟨hL, hPres⟩
    exact ⟨(hEq φ).mp hL, fun p hp => hPres p ((hTV p).mpr hp)⟩
  · rintro ⟨hL, hPres⟩
    exact ⟨(hEq φ).mpr hL, fun p hp => hPres p ((hTV p).mp hp)⟩

private theorem tvIter_stabilize (S : LogicSys) (L : Fragment S) (n : Nat)
    (hFix : ∀ φ : S.Form, tvIter S L n φ → tvIter S L (n + 1) φ) :
    ∀ (k : Nat) (φ : S.Form), tvIter S L (n + k) φ ↔ tvIter S L n φ
  | 0, _ => Iff.rfl
  | k + 1, φ => by
    have ih : ∀ ψ : S.Form, tvIter S L (n + k) ψ ↔ tvIter S L n ψ :=
      tvIter_stabilize S L n hFix k
    have hstep : tvStep S (tvIter S L (n + k)) φ ↔ tvStep S (tvIter S L n) φ :=
      tvStep_congr S (tvIter S L (n + k)) (tvIter S L n) ih φ
    have h0 : tvStep S (tvIter S L n) φ ↔ tvIter S L n φ :=
      ⟨fun h => h.1, hFix φ⟩
    exact hstep.trans h0

private theorem fixedPoint_tvSub_implies_elemSub (S : LogicSys) (L : Fragment S)
    (hFix : ∀ φ : S.Form, L φ → tvStep S L φ) (p : S.SubPair)
    (hTV : TVSub S L p) : ElemSub S L p :=
  fun φ hφ => (hFix φ hφ).2 p hTV

/-! ### Part 2: Syntactic First-Order Logic Tarski-Vaught Test -/

private theorem extEnv_comp {α β : Type} {k : Nat} (f : α → β) (a : α) (env : Fin k → α) :
    (fun i : Fin (k + 1) => f (extEnv a env i)) = extEnv (f a) (fun i => f (env i)) := by
  funext i
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ v' => rfl

private theorem tvSubFOL_implies_elemSubFOL_aux {A B : UnaryStruct} (h : UnarySub A B)
    (hTV : TVSubFOL h) :
    ∀ {k : Nat} (φ : FOLForm k) (env : Fin k → A.U),
      evalFOL A env φ ↔ evalFOL B (fun i => h.incl (env i)) φ
  | _, FOLForm.eq i j, env =>
      ⟨fun heq => congrArg h.incl heq, fun heq => h.inj heq⟩
  | _, FOLForm.relP i, env => h.presP (env i)
  | _, FOLForm.neg φ, env =>
      let ih := tvSubFOL_implies_elemSubFOL_aux h hTV φ env
      ⟨fun hna hb => hna (ih.mpr hb), fun hnb ha => hnb (ih.mp ha)⟩
  | _, FOLForm.and φ ψ, env =>
      let ih₁ := tvSubFOL_implies_elemSubFOL_aux h hTV φ env
      let ih₂ := tvSubFOL_implies_elemSubFOL_aux h hTV ψ env
      ⟨fun ⟨h₁, h₂⟩ => ⟨ih₁.mp h₁, ih₂.mp h₂⟩, fun ⟨h₁, h₂⟩ => ⟨ih₁.mpr h₁, ih₂.mpr h₂⟩⟩
  | k, FOLForm.ex φ, env => by
      constructor
      · rintro ⟨a, ha⟩
        have hb := (tvSubFOL_implies_elemSubFOL_aux h hTV φ (extEnv a env)).mp ha
        rw [extEnv_comp h.incl a env] at hb
        exact ⟨h.incl a, hb⟩
      · intro hB
        obtain ⟨a, haB⟩ := hTV k φ env hB
        rw [← extEnv_comp h.incl a env] at haB
        exact ⟨a, (tvSubFOL_implies_elemSubFOL_aux h hTV φ (extEnv a env)).mpr haB⟩

private theorem tvSubFOL_iff_elemSubFOL (A B : UnaryStruct) (h : UnarySub A B) :
    TVSubFOL h ↔ ElemSubFOL h := by
  constructor
  · intro hTV _ φ env
    exact tvSubFOL_implies_elemSubFOL_aux h hTV φ env
  · intro hElem k φ env hB
    have hA : evalFOL A env (FOLForm.ex φ) := (hElem k (FOLForm.ex φ) env).mpr hB
    obtain ⟨a, ha⟩ := hA
    have haB := (hElem (k + 1) φ (extEnv a env)).mp ha
    rw [extEnv_comp h.incl a env] at haB
    exact ⟨a, haB⟩

/-! ### Part 3: Concrete 2-Step Stabilization Witness `twoStepLogic` -/

private theorem pair0_tvSub_0 : TVSub twoStepLogic (tvIter twoStepLogic fullFrag 0) ⟨0, by decide⟩ := by
  intro φ _ ⟨b, hb⟩
  cases φ with
  | mk v hv =>
    cases v with
    | zero => exact ⟨⟨0, by decide⟩, trivial⟩
    | succ v' =>
      cases v' with
      | zero => exact False.elim hb
      | succ v'' =>
        cases v'' with
        | zero => exact False.elim hb
        | succ v''' =>
          exact False.elim (Nat.not_lt_zero v''' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem not_tvIter_1_f2 : ¬ tvIter twoStepLogic fullFrag 1 ⟨2, by decide⟩ := by
  intro h1
  have hPres := h1.2 ⟨0, by decide⟩ pair0_tvSub_0 ⟨0, by decide⟩
  exact hPres.mp trivial

private theorem not_pair1_tvSub_0 : ¬ TVSub twoStepLogic (tvIter twoStepLogic fullFrag 0) ⟨1, by decide⟩ := by
  intro hTV
  have hEx : ∃ b : twoStepLogic.Elem (twoStepLogic.subB ⟨1, by decide⟩),
      twoStepLogic.sat (twoStepLogic.subB ⟨1, by decide⟩) ⟨2, by decide⟩ b :=
    ⟨⟨1, by decide⟩, trivial⟩
  obtain ⟨a, ha⟩ := hTV ⟨2, by decide⟩ trivial hEx
  exact ha

private theorem tvIter_1_f1 : tvIter twoStepLogic fullFrag 1 ⟨1, by decide⟩ := by
  refine ⟨trivial, ?_⟩
  intro p hp a
  cases p with
  | mk v hv =>
    cases v with
    | zero => exact ⟨fun h => h, fun h => h⟩
    | succ v' =>
      cases v' with
      | zero => exact False.elim (not_pair1_tvSub_0 hp)
      | succ v'' =>
        exact False.elim (Nat.not_lt_zero v'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

private theorem pair1_tvSub_1 : TVSub twoStepLogic (tvIter twoStepLogic fullFrag 1) ⟨1, by decide⟩ := by
  intro φ hφ ⟨b, hb⟩
  cases φ with
  | mk v hv =>
    cases v with
    | zero => exact ⟨⟨0, by decide⟩, trivial⟩
    | succ v' =>
      cases v' with
      | zero => exact False.elim hb
      | succ v'' =>
        cases v'' with
        | zero => exact False.elim (not_tvIter_1_f2 hφ)
        | succ v''' =>
          exact False.elim (Nat.not_lt_zero v''' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem not_tvIter_2_f1 : ¬ tvIter twoStepLogic fullFrag 2 ⟨1, by decide⟩ := by
  intro h2
  have hPres := h2.2 ⟨1, by decide⟩ pair1_tvSub_1 ⟨0, by decide⟩
  exact hPres.mp trivial

private theorem tvIter_all_f0 : ∀ n : Nat, tvIter twoStepLogic fullFrag n ⟨0, by decide⟩
  | 0 => trivial
  | n + 1 => ⟨tvIter_all_f0 n, fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩

private theorem twoStepLogic_fix2 :
    ∀ φ : twoStepLogic.Form,
      tvIter twoStepLogic fullFrag 2 φ → tvIter twoStepLogic fullFrag 3 φ := by
  intro φ h2
  cases φ with
  | mk v hv =>
    cases v with
    | zero => exact tvIter_all_f0 3
    | succ v' =>
      cases v' with
      | zero => exact False.elim (not_tvIter_2_f1 h2)
      | succ v'' =>
        cases v'' with
        | zero => exact False.elim (not_tvIter_1_f2 h2.1)
        | succ v''' =>
          exact False.elim (Nat.not_lt_zero v''' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem twoStepLogic_part :
    tvIter twoStepLogic fullFrag 0 ⟨2, by decide⟩ ∧
    ¬ tvIter twoStepLogic fullFrag 1 ⟨2, by decide⟩ ∧
    tvIter twoStepLogic fullFrag 1 ⟨1, by decide⟩ ∧
    ¬ tvIter twoStepLogic fullFrag 2 ⟨1, by decide⟩ ∧
    tvIter twoStepLogic fullFrag 2 ⟨0, by decide⟩ ∧
    ∀ (k : Nat) (φ : twoStepLogic.Form),
      tvIter twoStepLogic fullFrag (2 + k) φ ↔ tvIter twoStepLogic fullFrag 2 φ :=
  ⟨trivial, not_tvIter_1_f2, tvIter_1_f1, not_tvIter_2_f1, tvIter_all_f0 2,
   tvIter_stabilize twoStepLogic fullFrag 2 twoStepLogic_fix2⟩

end OMA.S_mo_386478

theorem OMA.solution : type_of% @OMA.S_mo_386478.main :=
  ⟨⟨OMA.S_mo_386478.elemSub_implies_tvSub,
    OMA.S_mo_386478.tvIter_antitone,
    OMA.S_mo_386478.tvSub_tvIter_mono,
    OMA.S_mo_386478.tvIter_stabilize,
    OMA.S_mo_386478.fixedPoint_tvSub_implies_elemSub⟩,
   OMA.S_mo_386478.tvSubFOL_iff_elemSubFOL,
   OMA.S_mo_386478.twoStepLogic_part⟩
