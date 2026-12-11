import OMAStatements.S_mo_405055

namespace OMA.Mo405055
open OMA.S_mo_405055

private theorem lift_comp (f g : ℕ → ℕ) :
    liftRen (f ∘ g) = liftRen f ∘ liftRen g := by
  funext n
  cases n <;> rfl

private theorem ren_comp (f g : ℕ → ℕ) (p : Formula) :
    rename f (rename g p) = rename (f ∘ g) p := by
  induction p generalizing f g <;> simp [rename, *, List.map_map, lift_comp]

private theorem ren_id (p : Formula) : rename id p = p := by
  have h : liftRen id = id := by funext n; cases n <;> rfl
  induction p <;> simp [rename, *]

private theorem shift_ren (f : ℕ → ℕ) (p : Formula) :
    rename (liftRen f) (shift p) = shift (rename f p) := by
  simp only [shift, ren_comp]
  rfl

private theorem inst_ren (f : ℕ → ℕ) (t : ℕ) (p : Formula) :
    rename f (inst0 t p) = inst0 (f t) (rename (liftRen f) p) := by
  simp only [inst0, ren_comp]
  congr 1
  funext n
  cases n <;> rfl

private theorem weak {Γ Δ : List Formula} {p : Formula}
    (h : Provable Γ p) (inc : ∀ {q}, q ∈ Γ → q ∈ Δ) : Provable Δ p := by
  induction h generalizing Δ with
  | ax h => exact .ax (inc h)
  | botE _ ih => exact .botE (ih inc)
  | andI _ _ ih ih' => exact .andI (ih inc) (ih' inc)
  | andEL _ ih => exact .andEL (ih inc)
  | andER _ ih => exact .andER (ih inc)
  | orIL _ ih => exact .orIL (ih inc)
  | orIR _ ih => exact .orIR (ih inc)
  | orE _ _ _ ih il ir =>
      refine .orE (ih inc) (il ?_) (ir ?_) <;>
        simp only [List.mem_cons] <;> exact fun h => h.imp id inc
  | impI _ ih =>
      apply Provable.impI (ih ?_)
      simp only [List.mem_cons]
      exact fun h => h.imp id inc
  | impE _ _ ih ih' => exact .impE (ih inc) (ih' inc)
  | allI _ ih =>
      apply Provable.allI (ih ?_)
      intro q h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨r, inc hr, rfl⟩
  | allE t _ ih => exact .allE t (ih inc)
  | exI t _ ih => exact .exI t (ih inc)
  | exE _ _ ih ih' =>
      refine .exE (ih inc) (ih' ?_)
      intro q h
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨r, inc hr, rfl⟩))

private theorem ren_proof {Γ : List Formula} {p : Formula}
    (h : Provable Γ p) (f : ℕ → ℕ) : Provable (Γ.map (rename f)) (rename f p) := by
  have maps (Γ : List Formula) (f : ℕ → ℕ) :
      (Γ.map shift).map (rename (liftRen f)) = (Γ.map (rename f)).map shift := by
    simp only [List.map_map, Function.comp_def, shift_ren]
  induction h generalizing f with
  | ax h => exact .ax (List.mem_map.mpr ⟨_, h, rfl⟩)
  | botE _ ih => exact .botE (ih f)
  | andI _ _ ih ih' => exact .andI (ih f) (ih' f)
  | andEL _ ih => exact .andEL (ih f)
  | andER _ ih => exact .andER (ih f)
  | orIL _ ih => exact .orIL (ih f)
  | orIR _ ih => exact .orIR (ih f)
  | orE _ _ _ ih il ir => exact .orE (ih f) (il f) (ir f)
  | impI _ ih => exact .impI (ih f)
  | impE _ _ ih ih' => exact .impE (ih f) (ih' f)
  | allI _ ih =>
      apply Provable.allI
      simpa only [maps] using ih (liftRen f)
  | allE t _ ih =>
      rw [inst_ren]
      exact .allE (f t) (ih f)
  | exI t _ ih =>
      apply Provable.exI (f t)
      simpa only [inst_ren] using ih f
  | exE _ _ ih ih' =>
      refine .exE (ih f) ?_
      simpa only [List.map_cons, maps, shift_ren] using ih' (liftRen f)

private theorem env_lift {D : Type} (d : D) (ρ : ℕ → D) (f : ℕ → ℕ) :
    envCons d ρ ∘ liftRen f = envCons d (ρ ∘ f) := by
  funext n
  cases n <;> rfl

private theorem env_trans {D E : Type} (g : D → E) (d : D) (ρ : ℕ → D) :
    g ∘ envCons d ρ = envCons (g d) (g ∘ ρ) := by
  funext n
  cases n <;> rfl

private theorem env_inst {D : Type} (ρ : ℕ → D) (t : ℕ) :
    ρ ∘ (fun n => match n with | 0 => t | k + 1 => k) = envCons (ρ t) ρ := by
  funext n
  cases n <;> rfl

private theorem env_shift {D : Type} (d : D) (ρ : ℕ → D) :
    envCons d ρ ∘ (· + 1) = ρ := rfl

private def entails (a b : Formula) : Prop := Provable [a] b

private theorem hyp {Γ : List Formula} {a : Formula} : Provable (a :: Γ) a :=
  .ax (List.mem_cons_self ..)

private theorem addHyp {Γ : List Formula} {a b : Formula} (h : Provable Γ a) :
    Provable (b :: Γ) a := weak h (fun hm => List.mem_cons_of_mem _ hm)

private theorem applyEntails {Γ : List Formula} {a b : Formula}
    (h : entails a b) (ha : Provable Γ a) : Provable Γ b :=
  .impE (weak (.impI h : Provable [] (.imp a b)) (by simp)) ha

private theorem etrans {a b c : Formula} (h : entails a b) (g : entails b c) :
    entails a c := applyEntails g h

private theorem andAdj {a b c : Formula} :
    entails a (.imp b c) ↔ entails (.and a b) c := by
  constructor
  · intro h
    exact .impE (applyEntails h (.andEL hyp)) (.andER hyp)
  · intro h
    exact .impI (applyEntails h (.andI (addHyp hyp) hyp))

private theorem bound_rename (p : Formula) :
    ∃ k : ℕ, ∀ f g : ℕ → ℕ, (∀ n < k, f n = g n) → rename f p = rename g p := by
  induction p with
  | bot => exact ⟨0, fun _ _ _ => rfl⟩
  | pred p args =>
      have h : ∃ k : ℕ, ∀ n ∈ args, n < k := by
        induction args with
        | nil => exact ⟨0, by simp⟩
        | cons a xs ih =>
            obtain ⟨k, hk⟩ := ih
            refine ⟨max (a + 1) k, ?_⟩
            intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
            · exact lt_of_lt_of_le (hk _ hn) (le_max_right ..)
      obtain ⟨k, hk⟩ := h
      exact ⟨k, fun f g hfg => congrArg (Formula.pred p)
        (List.map_congr_left fun n hn => hfg n (hk n hn))⟩
  | and a b ih ih' | or a b ih ih' | imp a b ih ih' =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := ih'
      refine ⟨max k l, fun f g h => ?_⟩
      simp only [rename,
        hk f g (fun n hn => h n (lt_of_lt_of_le hn (le_max_left ..))),
        hl f g (fun n hn => h n (lt_of_lt_of_le hn (le_max_right ..)))]
  | all a ih | ex a ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k, fun f g h => ?_⟩
      simp only [rename]
      congr 1
      apply hk
      intro n hn
      cases n with
      | zero => rfl
      | succ n => exact congrArg Nat.succ (h n (Nat.lt_of_succ_lt hn))

private theorem fresh_rename (a b : Formula) :
    ∃ (t : ℕ) (f : ℕ → ℕ), rename f (inst0 t a) = a ∧ rename f b = shift b := by
  obtain ⟨k, hk⟩ := bound_rename a
  obtain ⟨l, hl⟩ := bound_rename b
  let t := max k l
  let f : ℕ → ℕ := fun n => if n = t then 0 else n + 1
  refine ⟨t, f, ?_, ?_⟩
  · rw [inst0, ren_comp]
    calc
      _ = rename id a := by
        apply hk
        intro n hn
        cases n with
        | zero => simp [f]
        | succ n =>
            have hne : n ≠ t := ne_of_lt
              (lt_of_lt_of_le (Nat.lt_of_succ_lt hn) (le_max_left k l))
            simp [f, hne]
      _ = a := ren_id a
  · apply hl
    intro n hn
    have hne : n ≠ t := ne_of_lt (lt_of_lt_of_le hn (le_max_right k l))
    simp [f, hne]

private theorem all_rule (a b : Formula) (h : ∀ t, entails b (inst0 t a)) :
    entails b (.all a) := by
  obtain ⟨t, f, ha, hb⟩ := fresh_rename a b
  apply Provable.allI
  simpa only [List.map_cons, List.map_nil, ha, hb] using ren_proof (h t) f

private theorem ex_rule (a b : Formula) (h : ∀ t, entails (inst0 t a) b) :
    entails (.ex a) b := by
  obtain ⟨t, f, ha, hb⟩ := fresh_rename a b
  refine .exE hyp (weak ?_ (fun hm => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm))))
  simpa only [List.map_cons, List.map_nil, ha, hb] using ren_proof (h t) f

private def syntacticSetoid : Setoid Formula where
  r a b := entails a b ∧ entails b a
  iseqv := ⟨fun _ => ⟨hyp, hyp⟩, fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨etrans h.1 g.1, etrans g.2 h.2⟩⟩

private abbrev Syn := Quotient syntacticSetoid

private def cls : Formula → Syn := Quotient.mk _

private instance : LE Syn :=
  ⟨fun a b => Quotient.liftOn₂ a b entails
    (fun _ _ _ _ h g => propext ⟨fun p => etrans h.2 (etrans p g.1),
      fun p => etrans h.1 (etrans p g.2)⟩)⟩

private theorem cls_le (a b : Formula) : cls a ≤ cls b ↔ entails a b := Iff.rfl

private instance : PartialOrder Syn where
  le_refl a := Quotient.inductionOn a (fun _ => hyp)
  le_trans a b c := Quotient.inductionOn₃ a b c (fun _ _ _ => etrans)
  le_antisymm a b := Quotient.inductionOn₂ a b (fun _ _ h g => Quotient.sound ⟨h, g⟩)

private theorem and_map {a a' b b' : Formula} (h : entails a a') (g : entails b b') :
    entails (.and a b) (.and a' b') :=
  .andI (applyEntails h (.andEL hyp)) (applyEntails g (.andER hyp))

private theorem or_map {a a' b b' : Formula} (h : entails a a') (g : entails b b') :
    entails (.or a b) (.or a' b') :=
  .orE hyp (.orIL (applyEntails h hyp)) (.orIR (applyEntails g hyp))

private theorem imp_map {a a' b b' : Formula} (h : entails a' a) (g : entails b b') :
    entails (.imp a b) (.imp a' b') :=
  .impI (applyEntails g (.impE (addHyp hyp) (applyEntails h hyp)))

private def synAnd : Syn → Syn → Syn :=
  Quotient.map₂ Formula.and fun _ _ h _ _ g =>
    ⟨and_map h.1 g.1, and_map h.2 g.2⟩

private def synOr : Syn → Syn → Syn :=
  Quotient.map₂ Formula.or fun _ _ h _ _ g =>
    ⟨or_map h.1 g.1, or_map h.2 g.2⟩

private def synImp : Syn → Syn → Syn :=
  Quotient.map₂ Formula.imp fun _ _ h _ _ g =>
    ⟨imp_map h.2 g.1, imp_map h.1 g.2⟩

private instance : Lattice Syn where
  inf := synAnd
  sup := synOr
  inf_le_left a b := Quotient.inductionOn₂ a b (fun _ _ => Provable.andEL hyp)
  inf_le_right a b := Quotient.inductionOn₂ a b (fun _ _ => Provable.andER hyp)
  le_inf a b c := Quotient.inductionOn₃ a b c (fun _ _ _ => Provable.andI)
  le_sup_left a b := Quotient.inductionOn₂ a b (fun _ _ => Provable.orIL hyp)
  le_sup_right a b := Quotient.inductionOn₂ a b (fun _ _ => Provable.orIR hyp)
  sup_le a b c := Quotient.inductionOn₃ a b c
    (fun _ _ _ h g => Provable.orE hyp (applyEntails h hyp) (applyEntails g hyp))

private def truth : Formula := .imp .bot .bot

private instance : BoundedOrder Syn where
  top := cls truth
  bot := cls .bot
  le_top a := Quotient.inductionOn a (fun _ => Provable.impI hyp)
  bot_le a := Quotient.inductionOn a (fun _ => Provable.botE hyp)

private instance synHA : HeytingAlgebra Syn where
  himp := synImp
  le_himp_iff a b c := Quotient.inductionOn₃ a b c (fun _ _ _ => andAdj)
  compl a := synImp a (cls .bot)
  himp_bot _ := rfl

private theorem inst_lift (ρ : ℕ → ℕ) (d : ℕ) (a : Formula) :
    inst0 d (rename (liftRen ρ) a) = rename (envCons d ρ) a := by
  rw [inst0, ren_comp]
  congr 1
  funext n
  cases n <;> rfl

private def syntacticModel : HeytingModel where
  H := Syn
  instHA := synHA
  D := ℕ
  d0 := 0
  interp p args := cls (.pred p args)
  val a ρ := cls (rename ρ a)
  val_bot _ := rfl
  val_pred _ _ _ := rfl
  val_and _ _ _ := rfl
  val_or _ _ _ := rfl
  val_imp _ _ _ := rfl
  val_all a ρ := by
    constructor
    · intro d
      change entails (.all (rename (liftRen ρ) a)) (rename (envCons d ρ) a)
      rw [← inst_lift]
      exact .allE d hyp
    · intro x
      induction x using Quotient.inductionOn with
      | _ b =>
        change (∀ d, entails b (rename (envCons d ρ) a)) →
          entails b (.all (rename (liftRen ρ) a))
        intro h
        apply all_rule
        intro d
        rw [inst_lift]
        exact h d
  val_ex a ρ := by
    constructor
    · intro d
      change entails (rename (envCons d ρ) a) (.ex (rename (liftRen ρ) a))
      rw [← inst_lift]
      exact .exI d hyp
    · intro x
      induction x using Quotient.inductionOn with
      | _ b =>
        change (∀ d, entails (rename (envCons d ρ) a) b) →
          entails (.ex (rename (liftRen ρ) a)) b
        intro h
        apply ex_rule
        intro d
        rw [inst_lift]
        exact h d

private theorem complete (a : Formula) (h : ValidInHeyting a) : Provable [] a := by
  have he := h syntacticModel id
  change cls (rename id a) = cls truth at he
  rw [ren_id] at he
  have ht : entails truth a := (cls_le _ _).mp (ge_of_eq he)
  exact applyEntails ht (.impI hyp)

private theorem val_rename (M : HeytingModel) (a : Formula) (f : ℕ → ℕ) (ρ : ℕ → M.D) :
    M.val (rename f a) ρ = M.val a (ρ ∘ f) := by
  letI := M.instHA
  induction a generalizing f ρ with
  | bot => simp only [rename, M.val_bot]
  | pred p args => simp only [rename, M.val_pred, List.map_map]
  | and a b ih ih' => simp only [rename, M.val_and, ih, ih']
  | or a b ih ih' => simp only [rename, M.val_or, ih, ih']
  | imp a b ih ih' => simp only [rename, M.val_imp, ih, ih']
  | all a ih =>
      apply le_antisymm
      · apply (M.val_all a (ρ ∘ f)).2
        intro d
        rw [← env_lift, ← ih]
        exact (M.val_all (rename (liftRen f) a) ρ).1 d
      · apply (M.val_all (rename (liftRen f) a) ρ).2
        intro d
        rw [ih, env_lift]
        exact (M.val_all a (ρ ∘ f)).1 d
  | ex a ih =>
      apply le_antisymm
      · apply (M.val_ex (rename (liftRen f) a) ρ).2
        intro d
        rw [ih, env_lift]
        exact (M.val_ex a (ρ ∘ f)).1 d
      · apply (M.val_ex a (ρ ∘ f)).2
        intro d
        rw [← env_lift, ← ih]
        exact (M.val_ex (rename (liftRen f) a) ρ).1 d

private theorem val_shift (M : HeytingModel) (a : Formula) (d : M.D) (ρ : ℕ → M.D) :
    M.val (shift a) (envCons d ρ) = M.val a ρ :=
  (val_rename M a _ _).trans (congrArg (M.val a) (env_shift d ρ))

private theorem val_inst (M : HeytingModel) (a : Formula) (t : ℕ) (ρ : ℕ → M.D) :
    M.val (inst0 t a) ρ = M.val a (envCons (ρ t) ρ) :=
  (val_rename M a _ _).trans (congrArg (M.val a) (env_inst ρ t))

private theorem hsound (M : HeytingModel) {Γ : List Formula} {a : Formula}
    (h : Provable Γ a) : letI := M.instHA
    ∀ (ρ : ℕ → M.D) (x : M.H), (∀ b ∈ Γ, x ≤ M.val b ρ) → x ≤ M.val a ρ := by
  letI := M.instHA
  induction h with
  | ax h => exact fun ρ x hx => hx _ h
  | botE _ ih =>
      intro ρ x hx
      have hh := ih ρ x hx
      rw [M.val_bot] at hh
      exact hh.trans bot_le
  | andI _ _ ih ih' =>
      intro ρ x hx
      rw [M.val_and]
      exact le_inf (ih ρ x hx) (ih' ρ x hx)
  | andEL _ ih =>
      intro ρ x hx
      have hh := ih ρ x hx
      rw [M.val_and] at hh
      exact hh.trans inf_le_left
  | andER _ ih =>
      intro ρ x hx
      have hh := ih ρ x hx
      rw [M.val_and] at hh
      exact hh.trans inf_le_right
  | orIL _ ih =>
      intro ρ x hx
      rw [M.val_or]
      exact (ih ρ x hx).trans le_sup_left
  | orIR _ ih =>
      intro ρ x hx
      rw [M.val_or]
      exact (ih ρ x hx).trans le_sup_right
  | @orE Γ a b c _ _ _ ih il ir =>
      intro ρ x hx
      have hbranch : ∀ q : Formula,
          (∀ y : M.H, (∀ z ∈ q :: Γ, y ≤ M.val z ρ) → y ≤ M.val c ρ) →
          M.val q ρ ≤ x ⇨ M.val c ρ := by
        intro q hq
        apply le_himp_iff.mpr
        apply hq
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact inf_le_left
        · exact inf_le_right.trans (hx _ hz)
      have hd := ih ρ x hx
      rw [M.val_or] at hd
      have hh := le_himp_iff.mp (hd.trans (sup_le (hbranch a (il ρ)) (hbranch b (ir ρ))))
      simpa only [inf_idem] using hh
  | impI _ ih =>
      intro ρ x hx
      rw [M.val_imp, le_himp_iff]
      apply ih
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact inf_le_right
      · exact inf_le_left.trans (hx _ hb)
  | impE _ _ ih ih' =>
      intro ρ x hx
      have hh := ih ρ x hx
      rw [M.val_imp] at hh
      exact (le_inf le_rfl (ih' ρ x hx)).trans (le_himp_iff.mp hh)
  | allI _ ih =>
      intro ρ x hx
      apply (M.val_all _ ρ).2
      intro d
      apply ih
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      rw [val_shift]
      exact hx _ hc
  | allE t _ ih =>
      intro ρ x hx
      rw [val_inst]
      exact (ih ρ x hx).trans ((M.val_all _ ρ).1 (ρ t))
  | exI t _ ih =>
      intro ρ x hx
      have hh := ih ρ x hx
      rw [val_inst] at hh
      exact hh.trans ((M.val_ex _ ρ).1 (ρ t))
  | @exE Γ a b _ _ ih ih' =>
      intro ρ x hx
      have hl : M.val (.ex a) ρ ≤ x ⇨ M.val b ρ := by
        apply (M.val_ex a ρ).2
        intro d
        apply le_himp_iff.mpr
        rw [← val_shift M b d ρ]
        apply ih'
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact inf_le_left
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          rw [val_shift]
          exact inf_le_right.trans (hx _ he)
      have hh := le_himp_iff.mp ((ih ρ x hx).trans hl)
      simpa only [inf_idem] using hh

private theorem soundH {a : Formula} (h : Provable [] a) : ValidInHeyting a := by
  intro M ρ
  letI := M.instHA
  exact le_antisymm le_top (hsound M h ρ ⊤ (by simp))

private def move {M : KripkeModel} {u v : M.World} (h : M.le u v)
    (ρ : ℕ → M.Dom u) : ℕ → M.Dom v := M.trans h ∘ ρ

private theorem move_refl {M : KripkeModel} {u : M.World} (ρ : ℕ → M.Dom u) :
    move (M.le_refl u) ρ = ρ := by
  funext n
  exact M.trans_refl u (ρ n)

private theorem move_comp {M : KripkeModel} {u v w : M.World} (h : M.le u v)
    (g : M.le v w) (ρ : ℕ → M.Dom u) :
    move g (move h ρ) = move (M.le_trans h g) ρ := by
  funext n
  exact M.trans_comp h g (ρ n)

private theorem forces_rename (M : KripkeModel) (a : Formula) (f : ℕ → ℕ)
    (w : M.World) (ρ : ℕ → M.Dom w) :
    Forces M w ρ (rename f a) ↔ Forces M w (ρ ∘ f) a := by
  induction a generalizing f w ρ with
  | bot => rfl
  | pred p args => simp only [rename, Forces, List.map_map]
  | and a b ih ih' => simp only [rename, Forces, ih, ih']
  | or a b ih ih' => simp only [rename, Forces, ih, ih']
  | imp a b ih ih' => simp only [rename, Forces, ih, ih', Function.comp_def]
  | all a ih =>
      simp only [rename, Forces, ih, env_lift]
      rfl
  | ex a ih => simp only [rename, Forces, ih, env_lift]

private theorem forces_shift (M : KripkeModel) (a : Formula) (w : M.World)
    (d : M.Dom w) (ρ : ℕ → M.Dom w) :
    Forces M w (envCons d ρ) (shift a) ↔ Forces M w ρ a := by
  rw [shift, forces_rename, env_shift]

private theorem forces_inst (M : KripkeModel) (a : Formula) (t : ℕ) (w : M.World)
    (ρ : ℕ → M.Dom w) :
    Forces M w ρ (inst0 t a) ↔ Forces M w (envCons (ρ t) ρ) a := by
  exact (forces_rename M a _ w ρ).trans
    (Iff.of_eq (congrArg (fun σ => Forces M w σ a) (env_inst ρ t)))

private theorem persist {M : KripkeModel} (a : Formula) {u v : M.World} {ρ : ℕ → M.Dom u}
    (h : M.le u v) (ha : Forces M u ρ a) : Forces M v (move h ρ) a := by
  induction a generalizing u v with
  | bot => exact False.elim ha
  | pred p args =>
      simpa only [Forces, move, List.map_map] using M.forcesPred_mono h p (args.map ρ) ha
  | and a b ih ih' => exact ⟨ih h ha.1, ih' h ha.2⟩
  | or a b ih ih' => exact ha.elim (fun h₀ => Or.inl (ih h h₀)) (fun h₀ => Or.inr (ih' h h₀))
  | imp a b =>
      intro w g
      change Forces M w (move g (move h ρ)) a → Forces M w (move g (move h ρ)) b
      rw [move_comp]
      exact ha w (M.le_trans h g)
  | all a =>
      intro w g d
      change Forces M w (envCons d (move g (move h ρ))) a
      rw [move_comp]
      exact ha w (M.le_trans h g) d
  | ex a ih =>
      obtain ⟨d, hd⟩ := ha
      refine ⟨M.trans h d, ?_⟩
      have hh := ih h hd
      rwa [move, env_trans] at hh

private theorem ksound (M : KripkeModel) {Γ : List Formula} {a : Formula}
    (h : Provable Γ a) :
    ∀ w ρ, (∀ b ∈ Γ, Forces M w ρ b) → Forces M w ρ a := by
  induction h with
  | ax h => exact fun w ρ hΓ => hΓ _ h
  | botE _ ih => exact fun w ρ hΓ => False.elim (ih w ρ hΓ)
  | andI _ _ ih ih' => exact fun w ρ hΓ => ⟨ih w ρ hΓ, ih' w ρ hΓ⟩
  | andEL _ ih => exact fun w ρ hΓ => (ih w ρ hΓ).1
  | andER _ ih => exact fun w ρ hΓ => (ih w ρ hΓ).2
  | orIL _ ih => exact fun w ρ hΓ => Or.inl (ih w ρ hΓ)
  | orIR _ ih => exact fun w ρ hΓ => Or.inr (ih w ρ hΓ)
  | orE _ _ _ ih il ir =>
      intro w ρ hΓ
      rcases ih w ρ hΓ with hl | hr
      · exact il w ρ (fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hl) (hΓ b))
      · exact ir w ρ (fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hr) (hΓ b))
  | impI _ ih =>
      intro w ρ hΓ v hwv ha
      apply ih v (move hwv ρ)
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact persist b hwv (hΓ b hb)
  | impE _ _ ih ih' =>
      intro w ρ hΓ
      have hh := ih w ρ hΓ w (M.le_refl w)
      change Forces M w (move (M.le_refl w) ρ) _ → Forces M w (move (M.le_refl w) ρ) _ at hh
      rw [move_refl] at hh
      exact hh (ih' w ρ hΓ)
  | allI _ ih =>
      intro w ρ hΓ v hwv d
      apply ih
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact (forces_shift M c v d (move hwv ρ)).mpr (persist c hwv (hΓ c hc))
  | allE t _ ih =>
      intro w ρ hΓ
      apply (forces_inst M _ t w ρ).mpr
      have hh := ih w ρ hΓ w (M.le_refl w) (ρ t)
      change Forces M w (envCons (ρ t) (move (M.le_refl w) ρ)) _ at hh
      rwa [move_refl] at hh
  | exI t _ ih =>
      intro w ρ hΓ
      exact ⟨ρ t, (forces_inst M _ t w ρ).mp (ih w ρ hΓ)⟩
  | exE _ _ ih ih' =>
      intro w ρ hΓ
      obtain ⟨d, hd⟩ := ih w ρ hΓ
      apply (forces_shift M _ w d ρ).mp
      apply ih'
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hd
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        exact (forces_shift M c w d ρ).mpr (hΓ c hc)

private theorem soundK {a : Formula} (h : Provable [] a) : ValidInKripke a :=
  fun M w ρ => ksound M h w ρ (by simp)

private def P (M : KripkeModel) (w : M.World) (d : M.Dom w) : Prop :=
  M.forcesPred w 0 [d]

private def Q (M : KripkeModel) (w : M.World) : Prop :=
  M.forcesPred w 1 []

private theorem dns_view (M : KripkeModel) (w : M.World) (ρ : ℕ → M.Dom w) :
    Forces M w ρ dnsFormula ↔
      ∀ u, M.le w u →
        (∀ v, M.le u v → ∀ d : M.Dom v, ∀ s (h : M.le v s),
          (∀ t (g : M.le s t), P M t (M.trans g (M.trans h d)) → False) → False) →
        ∀ v, M.le u v →
          (∀ s, M.le v s → (∀ t, M.le s t → ∀ d : M.Dom t, P M t d) → False) → False :=
  Iff.rfl

private theorem cd_view (M : KripkeModel) (w : M.World) (ρ : ℕ → M.Dom w) :
    Forces M w ρ cdFormula ↔
      ∀ u, M.le w u → (∀ v, M.le u v → ∀ d : M.Dom v, P M v d ∨ Q M v) →
        (∀ v, M.le u v → ∀ d : M.Dom v, P M v d) ∨ Q M u :=
  Iff.rfl

private theorem lem_view (M : KripkeModel) (w : M.World) (ρ : ℕ → M.Dom w) :
    Forces M w ρ lemFormula ↔ Q M w ∨ (∀ v, M.le w v → Q M v → False) :=
  Iff.rfl

private theorem maximal_list (M : KripkeModel)
    (dec : ∀ u v, Decidable (M.le u v)) (ws : List M.World) (u : M.World) :
    ∃ v, M.le u v ∧ ∀ z ∈ ws, M.le v z → z = v := by
  induction ws generalizing u with
  | nil => exact ⟨u, M.le_refl u, by simp⟩
  | cons a ws ih =>
      cases dec u a with
      | isTrue hua =>
          obtain ⟨v, hav, hv⟩ := ih a
          refine ⟨v, M.le_trans hua hav, ?_⟩
          intro z hz hvz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact M.le_antisymm hav hvz
          · exact hv z hz hvz
      | isFalse hua =>
          obtain ⟨v, huv, hv⟩ := ih u
          refine ⟨v, huv, ?_⟩
          intro z hz hvz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact False.elim (hua (M.le_trans huv hvz))
          · exact hv z hz hvz

private theorem finite_dn {D : Type} (R : D → Prop)
    (h : ∀ d, ¬¬ R d) (ds : List D) : ¬¬ (∀ d ∈ ds, R d) := by
  induction ds with
  | nil => exact fun hn => hn (by simp)
  | cons a ds ih =>
      intro hn
      apply h a
      intro ha
      apply ih
      intro ht
      exact hn (fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ ha) (ht d))

private theorem dns_finite (M : KripkeModel)
    (cover : ∃ ws : List M.World, ∀ w : M.World, w ∈ ws)
    (dec : ∀ u v, Decidable (M.le u v))
    (domains : ∀ w : M.World, ∃ ds : List (M.Dom w), ∀ d : M.Dom w, d ∈ ds)
    (w : M.World) (ρ : ℕ → M.Dom w) : Forces M w ρ dnsFormula := by
  obtain ⟨ws, hws⟩ := cover
  apply (dns_view M w ρ).mpr
  intro u _ hu v huv hv
  obtain ⟨s, hvs, hs⟩ := maximal_list M dec ws v
  obtain ⟨ds, hds⟩ := domains s
  have hd : ∀ d : M.Dom s, ¬¬ P M s d := by
    intro d hn
    apply hu s (M.le_trans huv hvs) d s (M.le_refl s)
    intro t hst ht
    have he : t = s := hs t (hws t) hst
    subst t
    change P M s (M.trans (M.le_refl s) (M.trans (M.le_refl s) d)) at ht
    apply hn
    simpa only [M.trans_refl] using ht
  apply finite_dn (P M s) hd ds
  intro hp
  apply hv s hvs
  intro t hst d
  have he : t = s := hs t (hws t) hst
  subst t
  exact hp d (hds d)

private theorem cd_constant (M : KripkeModel)
    (surj : ∀ u v (h : M.le u v) (d : M.Dom v), ∃ e : M.Dom u, M.trans h e = d)
    (dec : ∀ w p args, Decidable (M.forcesPred w p args)) (w : M.World) (ρ : ℕ → M.Dom w) :
    Forces M w ρ cdFormula := by
  apply (cd_view M w ρ).mpr
  intro u _ hu
  cases dec u 1 [] with
  | isTrue h => exact Or.inr h
  | isFalse h =>
      apply Or.inl
      intro v huv d
      obtain ⟨e, rfl⟩ := surj u v huv d
      rcases hu u (M.le_refl u) e with hp | hq
      · exact M.forcesPred_mono huv 0 [e] hp
      · exact False.elim (h hq)

private theorem lem_single (M : KripkeModel) (single : ∀ u v : M.World, u = v)
    (dec : ∀ w p args, Decidable (M.forcesPred w p args)) (w : M.World) (ρ : ℕ → M.Dom w) :
    Forces M w ρ lemFormula := by
  apply (lem_view M w ρ).mpr
  cases dec w 1 [] with
  | isTrue h => exact Or.inl h
  | isFalse h =>
      apply Or.inr
      intro v _ hv
      cases single v w
      exact h hv

private def natModel (A R : ℕ → ℕ → Prop) (S : ℕ → Prop)
    (a0 : ∀ w, A w 0) (aMono : ∀ {u v d}, u ≤ v → A u d → A v d)
    (rMono : ∀ {u v d}, u ≤ v → R u d → R v d)
    (sMono : ∀ {u v}, u ≤ v → S u → S v) : KripkeModel where
  World := ℕ
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  Dom w := {d : ℕ // A w d}
  dom0 w := ⟨0, a0 w⟩
  trans h d := ⟨d.val, aMono h d.property⟩
  trans_refl _ _ := rfl
  trans_comp _ _ _ := rfl
  forcesPred w p args := if p = 0 then ∀ d ∈ args, R w d.val else S w
  forcesPred_mono := by
    intro u v h p args hp
    by_cases hz : p = 0
    · simp only [if_pos hz] at hp ⊢
      intro d hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact rMono h (hp e he)
    · simp only [if_neg hz] at hp ⊢
      exact sMono h hp

private def dnsModel : KripkeModel :=
  natModel (fun _ _ => True) (fun w d => d ≤ w) (fun _ => False)
    (fun _ => trivial) (fun _ h => h) (fun h g => le_trans g h) (fun _ h => h)

private theorem dns_atom (w : ℕ) (d : dnsModel.Dom w) :
    P dnsModel w d ↔ d.val ≤ w := by
  change (∀ e ∈ [d], e.val ≤ w) ↔ d.val ≤ w
  simp only [List.mem_singleton]
  exact ⟨fun h => h d rfl, fun h e he => he.symm ▸ h⟩

private theorem dns_invalid : ¬ ValidInKripke dnsFormula := by
  intro valid
  have hh := (dns_view dnsModel (0 : ℕ) _).mp (valid dnsModel (0 : ℕ) (fun _ => dnsModel.dom0 (0 : ℕ)))
  refine hh (0 : ℕ) (Nat.le_refl 0) ?_ (0 : ℕ) (Nat.le_refl 0) ?_
  · intro v hv d s hs hn
    change ℕ at s
    let t : ℕ := max s d.val
    have hst : dnsModel.le s t := le_max_left ..
    apply hn t hst
    exact (dns_atom t _).mpr (le_max_right s d.val)
  · intro s hs hp
    change ℕ at s
    have hb := (dns_atom s ⟨s + 1, trivial⟩).mp (hp s (Nat.le_refl s) ⟨s + 1, trivial⟩)
    exact (Nat.not_succ_le_self s) hb

private def expandingModel : KripkeModel :=
  natModel (fun w d => d ≤ w) (fun _ d => d = 0) (fun w => 0 < w)
    Nat.zero_le (fun h g => le_trans g h) (fun _ h => h) (fun h g => lt_of_lt_of_le g h)

private theorem expanding_atom (w : ℕ) (d : expandingModel.Dom w) :
    P expandingModel w d ↔ d.val = 0 := by
  change (∀ e ∈ [d], e.val = 0) ↔ d.val = 0
  simp only [List.mem_singleton]
  exact ⟨fun h => h d rfl, fun h e he => he.symm ▸ h⟩

private theorem expanding_nullary (w : ℕ) : Q expandingModel w ↔ 0 < w := Iff.rfl

private theorem cd_invalid : ¬ ValidInKripke cdFormula := by
  intro valid
  have hh := (cd_view expandingModel (0 : ℕ) _).mp
    (valid expandingModel (0 : ℕ) (fun _ => expandingModel.dom0 (0 : ℕ))) (0 : ℕ) (Nat.le_refl 0)
  have ha : ∀ v, expandingModel.le (0 : ℕ) v → ∀ d : expandingModel.Dom v,
      P expandingModel v d ∨ Q expandingModel v := by
    intro v hv d
    change ℕ at v
    cases v with
    | zero => exact Or.inl ((expanding_atom 0 d).mpr (Nat.eq_zero_of_le_zero d.property))
    | succ v => exact Or.inr ((expanding_nullary (v + 1)).mpr (Nat.zero_lt_succ v))
  rcases hh ha with hp | hq
  · have hb := (expanding_atom 1 ⟨1, Nat.le_refl 1⟩).mp
      (hp (1 : ℕ) (Nat.zero_le 1) ⟨1, Nat.le_refl 1⟩)
    exact Nat.noConfusion hb
  · exact (Nat.lt_irrefl 0) ((expanding_nullary 0).mp hq)

private theorem lem_invalid : ¬ ValidInKripke lemFormula := by
  intro valid
  have hh := (lem_view expandingModel (0 : ℕ) _).mp
    (valid expandingModel (0 : ℕ) (fun _ => expandingModel.dom0 (0 : ℕ)))
  rcases hh with hp | hn
  · exact (Nat.lt_irrefl 0) ((expanding_nullary 0).mp hp)
  · exact hn (1 : ℕ) (Nat.zero_le 1) ((expanding_nullary 1).mpr (Nat.zero_lt_succ 0))

end OMA.Mo405055

open OMA.Mo405055 in
theorem OMA.solution : type_of% @OMA.S_mo_405055.main := by
  refine ⟨fun a => ⟨soundH, complete a⟩, fun _ => soundK,
    ⟨fun M ws dec ds => dns_finite M ws dec ds, fun h => dns_invalid (soundK h)⟩,
    cd_constant, fun h => cd_invalid (soundK h), lem_single, fun h => lem_invalid (soundK h)⟩
