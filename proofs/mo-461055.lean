import OMAStatements.S_mo_461055

namespace OMA.S_mo_461055

open Nat.Partrec

section RealizabilityBasics

lemma ofNatCode_encodeCode (c : Code) : Code.ofNatCode (Code.encodeCode c) = c := by
  simpa [Code.ofNatCode_eq, Code.encodeCode_eq] using Denumerable.ofNat_encode c

lemma kleeneApp_encode (c : Code) (n : ℕ) :
    kleeneApp (Code.encodeCode c) n = Code.eval c n := by
  simp [kleeneApp, ofNatCode_encodeCode]

lemma kleeneApp_const (m n : ℕ) :
    kleeneApp (Code.encodeCode (Code.const m)) n = Part.some m := by
  rw [kleeneApp_encode, Code.eval_const]

lemma rNot_zero_of_not_realizable {A : ℕ → Prop} (h : ¬ IsRealizable A) : rNot A 0 :=
  fun n hn => (h ⟨n, hn⟩).elim

lemma not_realizable_of_rNot {A : ℕ → Prop} {e : ℕ} (he : rNot A e) : ¬ IsRealizable A := by
  rintro ⟨n, hn⟩
  rcases he n hn with ⟨_, _, hfalse⟩
  exact hfalse

lemma rNot_rNot_zero_of_realizable {A : ℕ → Prop} (h : IsRealizable A) : rNot (rNot A) 0 :=
  rNot_zero_of_not_realizable fun ⟨_, he⟩ => not_realizable_of_rNot he h

lemma haltsIn_imp_dom {x y : ℕ} (h : haltsIn x y) : (kleeneApp x 0).Dom := by
  rcases Option.isSome_iff_exists.mp h with ⟨u, hu⟩
  exact Part.dom_iff_mem.mpr ⟨u, Code.evaln_sound hu⟩

/-- Any finite initial segment `{0, ..., y}` of halting values `φ_t(0)` has a strict upper bound. -/
lemma exists_strict_upper_bound (y : ℕ) :
    ∃ z : ℕ, ∀ t ≤ y, ∀ v, valBound t v z := by
  induction y with
  | zero =>
    by_cases hdom : (kleeneApp 0 0).Dom
    · refine ⟨(kleeneApp 0 0).get hdom + 1, fun t ht v w hw => ?_⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      have hmem : w ∈ kleeneApp 0 0 := Code.evaln_sound hw
      have hweq : w = (kleeneApp 0 0).get hdom := Part.mem_unique hmem (Part.get_mem hdom)
      omega
    · refine ⟨0, fun t ht v w hw => ?_⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      exact (hdom (Part.dom_iff_mem.mpr ⟨w, Code.evaln_sound hw⟩)).elim
  | succ y ih =>
    rcases ih with ⟨z₁, hz₁⟩
    by_cases hdom : (kleeneApp (y + 1) 0).Dom
    · refine ⟨max z₁ ((kleeneApp (y + 1) 0).get hdom + 1), fun t ht v w hw => ?_⟩
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · exact lt_of_lt_of_le (hz₁ t (Nat.lt_succ_iff.mp hlt) v w hw) (le_max_left _ _)
      · have hmem : w ∈ kleeneApp (y + 1) 0 := Code.evaln_sound hw
        have hweq : w = (kleeneApp (y + 1) 0).get hdom := Part.mem_unique hmem (Part.get_mem hdom)
        exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    · refine ⟨z₁, fun t ht v w hw => ?_⟩
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · exact hz₁ t (Nat.lt_succ_iff.mp hlt) v w hw
      · exact (hdom (Part.dom_iff_mem.mpr ⟨w, Code.evaln_sound hw⟩)).elim

/-- Classically, `yankovS x` is realizable if and only if `φ_x(0)` halts. -/
lemma yankovS_realizable_iff (x : ℕ) :
    IsRealizable (yankovS x) ↔ (kleeneApp x 0).Dom := by
  constructor
  · rintro ⟨e, he⟩
    exact haltsIn_imp_dom he.1
  · intro hdom
    have hmem : (kleeneApp x 0).get hdom ∈ Code.eval (Code.ofNatCode x) 0 := Part.get_mem hdom
    rcases Code.evaln_complete.mp hmem with ⟨y, hy⟩
    have hhalts : haltsIn x y := Option.isSome_iff_exists.mpr ⟨_, hy⟩
    rcases exists_strict_upper_bound y with ⟨z, hz⟩
    let c_v : ℕ := Code.encodeCode (Code.const 0)
    let c_imp : ℕ := Code.encodeCode (Code.const c_v)
    let c_t : ℕ := Code.encodeCode (Code.const c_imp)
    refine ⟨Nat.pair y (Nat.pair 0 (Nat.pair z c_t)), ?_⟩
    simp only [yankovS, rExists, rAnd, rAtom, Nat.unpair_pair]
    refine ⟨hhalts, fun t => ⟨c_imp, ?_, fun _ ht => ⟨c_v, ?_, fun v => ⟨0, ?_, hz t ht v⟩⟩⟩⟩
    · rw [kleeneApp_const]; exact Part.mem_some _
    · rw [kleeneApp_const]; exact Part.mem_some _
    · rw [kleeneApp_const]; exact Part.mem_some _

end RealizabilityBasics

section YankovProof

/-- Part 1 (Yankov's bound lemma): any realizer `k` of `¬¬S(x) → S(x)` bounds the halting
time of `φ_x(0)` whenever `φ_x(0)` halts. -/
lemma yankov_bound (x k : ℕ)
    (hk : rImp (rNot (rNot (yankovS x))) (yankovS x) k)
    (hdom : (kleeneApp x 0).Dom) : haltsIn x k := by
  have hreal : IsRealizable (yankovS x) := (yankovS_realizable_iff x).mpr hdom
  have hnn : rNot (rNot (yankovS x)) 0 := rNot_rNot_zero_of_realizable hreal
  rcases hk 0 hnn with ⟨m, hm_app, hm_S⟩
  set y : ℕ := (Nat.unpair m).1
  set p : ℕ := (Nat.unpair m).2
  set q : ℕ := (Nat.unpair p).2
  set z : ℕ := (Nat.unpair q).1
  set r : ℕ := (Nat.unpair q).2
  have hy_halts : haltsIn x y := hm_S.1
  have hr : rForall (fun t => rImp (rAtom (t ≤ y)) (rForall fun v => rAtom (valBound t v z))) r :=
    hm_S.2
  have hz_le_m : z ≤ m :=
    le_trans (Nat.unpair_left_le q)
      (le_trans (Nat.unpair_right_le p) (Nat.unpair_right_le m))
  rcases Code.evaln_complete.mp hm_app with ⟨v, hv⟩
  have hy_lt_k : y < k := by
    by_contra hnot
    have hky : k ≤ y := Nat.le_of_not_lt hnot
    rcases hr k with ⟨f₁, _, hf₁⟩
    rcases hf₁ 0 hky with ⟨f₂, _, hf₂⟩
    rcases hf₂ v with ⟨_, _, hvb⟩
    have hm_lt_z : m < z := hvb m hv
    exact Nat.not_lt_of_ge hz_le_m hm_lt_z
  rcases Option.isSome_iff_exists.mp hy_halts with ⟨u, hu⟩
  exact Option.isSome_iff_exists.mpr ⟨u, Code.evaln_mono (Nat.le_of_lt hy_lt_k) hu⟩

/-- Part 2: `∀ x, (¬¬S(x) → S(x)) → (¬S(x) ∨ ¬¬S(x))` is Kleene-realizable. -/
lemma antecedent_realizable :
    IsRealizable (rForall fun x =>
      rImp (rImp (rNot (rNot (yankovS x))) (yankovS x))
        (rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))))) := by
  let g : ℕ → ℕ := fun p =>
    (Code.evaln (Nat.unpair p).2 (Code.ofNatCode (Nat.unpair p).1) 0).casesOn
      (Nat.pair 0 0) (fun _ => Nat.pair 1 0)
  have hg_comp : Computable g := by
    have hev : Computable (fun p : ℕ =>
        Code.evaln (Nat.unpair p).2 (Code.ofNatCode (Nat.unpair p).1) 0) := by
      have h1 : Computable (fun p : ℕ => ((Nat.unpair p).2, Code.ofNatCode (Nat.unpair p).1)) :=
        (Primrec.snd.comp Primrec.unpair).to_comp.pair
          ((Computable.ofNat Code).comp (Primrec.fst.comp Primrec.unpair).to_comp)
      exact Code.primrec_evaln.to_comp.comp (h1.pair (Computable.const 0))
    exact Computable.option_casesOn hev (Computable.const (Nat.pair 0 0))
      (Computable.const (Nat.pair 1 0))
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hg_comp.partrec) with ⟨cg, hcg⟩
  let h : ℕ → ℕ := fun x => Code.encodeCode (Code.curry cg x)
  have hh_comp : Computable h :=
    Primrec.encode.to_comp.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const cg) Computable.id)
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hh_comp.partrec) with ⟨ch, hch⟩
  refine ⟨Code.encodeCode ch, fun x => ⟨h x, ?_, fun k hk => ⟨g (Nat.pair x k), ?_, ?_⟩⟩⟩
  · rw [kleeneApp_encode, hch]
    exact Part.mem_some _
  · change g (Nat.pair x k) ∈ kleeneApp (Code.encodeCode (Code.curry cg x)) k
    rw [kleeneApp_encode, Code.eval_curry, hcg]
    exact Part.mem_some _
  · dsimp only [g]
    rw [Nat.unpair_pair]
    cases hev : Code.evaln k (Code.ofNatCode x) 0 with
    | none =>
      left
      simp only [Nat.unpair_pair, true_and]
      apply rNot_zero_of_not_realizable
      intro hreal
      have hdom : (kleeneApp x 0).Dom := (yankovS_realizable_iff x).mp hreal
      have hhk : haltsIn x k := yankov_bound x k hk hdom
      simp [haltsIn, hev] at hhk
    | some u =>
      right
      simp only [Nat.unpair_pair, ne_eq, one_ne_zero, not_false_eq_true, true_and]
      have hdom : (kleeneApp x 0).Dom := Part.dom_iff_mem.mpr ⟨u, Code.evaln_sound hev⟩
      exact rNot_rNot_zero_of_realizable ((yankovS_realizable_iff x).mpr hdom)

/-- Part 3: `∀ x, ¬S(x) ∨ ¬¬S(x)` is not Kleene-realizable (by diagonalization against
the Halting problem via Kleene's recursion theorem). -/
lemma consequent_not_realizable :
    ¬ IsRealizable (rForall fun x =>
      rOr (rNot (yankovS x)) (rNot (rNot (yankovS x)))) := by
  rintro ⟨e, he⟩
  let diag : Code → ℕ →. ℕ := fun c _ =>
    (kleeneApp e (Code.encodeCode c)).bind fun m =>
      Nat.rfind fun _ => Part.some (decide ((Nat.unpair m).1 = 0))
  have hdiag : Partrec₂ diag := by
    have h1 : Partrec (fun p : Code × ℕ => kleeneApp e (Code.encodeCode p.1)) :=
      Code.eval_part.comp
        (Computable.const (Code.ofNatCode e)) (Primrec.encode.to_comp.comp Computable.fst)
    have h2 : Partrec (fun q : (Code × ℕ) × ℕ =>
        Nat.rfind fun _ => Part.some (decide ((Nat.unpair q.2).1 = 0))) := by
      have hpred : Computable (fun r : ((Code × ℕ) × ℕ) × ℕ => decide ((Nat.unpair r.1.2).1 = 0)) :=
        Primrec.to_comp <| PrimrecPred.decide <|
          Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 0)
      exact Partrec.rfind hpred.partrec
    exact (h1.bind h2.to₂).to₂
  rcases Code.fixed_point₂ hdiag with ⟨c, hc⟩
  let x : ℕ := Code.encodeCode c
  rcases he x with ⟨m, hm_app, hm_or⟩
  have hdiag_eq : kleeneApp x 0 =
      (kleeneApp e x).bind (fun m' => Nat.rfind fun _ => Part.some (decide ((Nat.unpair m').1 = 0))) := by
    rw [kleeneApp_encode, hc]
  rcases hm_or with ⟨hm0, hnot⟩ | ⟨hmne, hnn⟩
  · have hzero_mem : (0 : ℕ) ∈ kleeneApp x 0 := by
      rw [hdiag_eq, Part.mem_bind_iff]
      refine ⟨m, hm_app, ?_⟩
      refine (Nat.mem_rfind (p := fun _ => Part.some (decide ((Nat.unpair m).1 = 0)))).mpr ?_
      exact ⟨by simp [hm0], fun hk => (Nat.not_lt_zero _ hk).elim⟩
    have hreal : IsRealizable (yankovS x) :=
      (yankovS_realizable_iff x).mpr (Part.dom_iff_mem.mpr ⟨0, hzero_mem⟩)
    exact not_realizable_of_rNot hnot hreal
  · have hndom : ¬ (kleeneApp x 0).Dom := by
      intro hdom
      rcases Part.dom_iff_mem.mp hdom with ⟨u, hu⟩
      rw [hdiag_eq, Part.mem_bind_iff] at hu
      rcases hu with ⟨m', hm'_app, hm'_rfind⟩
      have hm'_eq : m' = m := Part.mem_unique hm'_app hm_app
      rw [hm'_eq] at hm'_rfind
      have htrue := ((Nat.mem_rfind (p := fun _ => Part.some (decide ((Nat.unpair m).1 = 0)))).mp hm'_rfind).1
      simp [hmne] at htrue
    have hnreal : ¬ IsRealizable (yankovS x) := fun h => hndom ((yankovS_realizable_iff x).mp h)
    exact not_realizable_of_rNot hnn ⟨0, rNot_zero_of_not_realizable hnreal⟩

/-- Part 4: The universal closure of Scott's axiom instantiated at `yankovS` is not
Kleene-realizable. -/
lemma scott_yankovS_not_realizable :
    ¬ IsRealizable (rForall fun x => scottFormula (yankovS x)) := by
  rintro ⟨e₁, he₁⟩
  rcases antecedent_realizable with ⟨e₂, he₂⟩
  let comp : ℕ →. ℕ := fun x =>
    (kleeneApp e₁ x).bind fun p => (kleeneApp e₂ x).bind fun q => kleeneApp p q
  have hcomp : Nat.Partrec comp := by
    have h1 : Partrec (fun x : ℕ => kleeneApp e₁ x) :=
      Code.eval_part.comp (Computable.const (Code.ofNatCode e₁)) Computable.id
    have h2 : Partrec (fun xp : ℕ × ℕ => kleeneApp e₂ xp.1) :=
      Code.eval_part.comp (Computable.const (Code.ofNatCode e₂)) Computable.fst
    have h3 : Partrec (fun xpq : (ℕ × ℕ) × ℕ => kleeneApp xpq.1.2 xpq.2) :=
      Code.eval_part.comp
        ((Computable.ofNat Code).comp (Computable.snd.comp Computable.fst)) Computable.snd
    exact Partrec.nat_iff.mp (h1.bind (h2.bind h3.to₂).to₂)
  rcases Code.exists_code.mp hcomp with ⟨c, hc⟩
  apply consequent_not_realizable
  refine ⟨Code.encodeCode c, fun x => ?_⟩
  rcases he₁ x with ⟨p, hp_app, hp_scott⟩
  rcases he₂ x with ⟨q, hq_app, hq_ant⟩
  rcases hp_scott q hq_ant with ⟨r, hr_app, hr_cons⟩
  refine ⟨r, ?_, hr_cons⟩
  rw [kleeneApp_encode, hc]
  exact Part.mem_bind_iff.mpr ⟨p, hp_app, Part.mem_bind_iff.mpr ⟨q, hq_app, hr_app⟩⟩

/-- Part 5: Scott's axiom has no uniform Kleene realizer across realizability predicates. -/
lemma scott_no_uniform_realizer :
    ¬ ∃ e : ℕ, ∀ (A : ℕ → Prop), scottFormula A e := by
  rintro ⟨e, he⟩
  apply scott_yankovS_not_realizable
  refine ⟨Code.encodeCode (Code.const e), fun x => ⟨e, ?_, he (yankovS x)⟩⟩
  rw [kleeneApp_const]
  exact Part.mem_some _

end YankovProof

end OMA.S_mo_461055

theorem OMA.solution : type_of% @OMA.S_mo_461055.main :=
  ⟨OMA.S_mo_461055.yankov_bound,
   OMA.S_mo_461055.antecedent_realizable,
   OMA.S_mo_461055.consequent_not_realizable,
   OMA.S_mo_461055.scott_yankovS_not_realizable,
   OMA.S_mo_461055.scott_no_uniform_realizer⟩
