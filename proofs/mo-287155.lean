import OMAStatements.S_mo_287155

namespace OMA.S_mo_287155.Proof

open OMA.S_mo_287155

/-! ## Section 1: Syntactic Derivations -/

private lemma shift_subst_var (c x : ℕ) :
    substVar c c (shiftVar (c + 1) x) = x := by
  unfold substVar shiftVar
  split_ifs <;> omega

private lemma shift_subst_self (A : Formula) : ∀ c : ℕ, (A.shift (c + 1)).subst c c = A := by
  induction A with
  | atom p x =>
    intro c
    simp only [Formula.shift, Formula.subst, shift_subst_var]
  | one => intro _; rfl
  | zero => intro _; rfl
  | top => intro _; rfl
  | tensor A B ihA ihB =>
    intro c
    simp only [Formula.shift, Formula.subst, ihA c, ihB c]
  | lolli A B ihA ihB =>
    intro c
    simp only [Formula.shift, Formula.subst, ihA c, ihB c]
  | oplus A B ihA ihB =>
    intro c
    simp only [Formula.shift, Formula.subst, ihA c, ihB c]
  | with_ A B ihA ihB =>
    intro c
    simp only [Formula.shift, Formula.subst, ihA c, ihB c]
  | bang A ihA =>
    intro c
    simp only [Formula.shift, Formula.subst, ihA c]
  | ex A ihA =>
    intro c
    simp only [Formula.shift, Formula.subst, ihA (c + 1)]

private lemma modal_var {allowCut : Bool} {Γ : List Formula} {A : Formula} (h : A ∈ Γ) :
    Prov allowCut Γ [] A :=
  .derelict h (.id Γ A)

private lemma tensorR_nil {allowCut : Bool} {Γ : List Formula} {A B : Formula}
    (hA : Prov allowCut Γ [] A) (hB : Prov allowCut Γ [] B) :
    Prov allowCut Γ [] (.tensor A B) :=
  .tensorR hA hB

private lemma bang_tensor_iff (A B : Formula) :
    Prov true [] [.bang (.tensor A B)] (.tensor (.bang A) (.bang B)) ∧
    Prov true [] [.tensor (.bang A) (.bang B)] (.bang (.tensor A B)) := by
  constructor
  · apply Prov.bangL
    apply Prov.modalTensorL
    exact tensorR_nil
      (.bangR (modal_var (by simp)))
      (.bangR (modal_var (by simp)))
  · apply Prov.tensorL
    apply Prov.bangL
    apply Prov.bangL
    apply Prov.bangR
    exact tensorR_nil
      (modal_var (by simp))
      (modal_var (by simp))

private lemma bang_oplus_iff (A B : Formula) :
    Prov true [] [.bang (.oplus A B)] (.oplus (.bang A) (.bang B)) ∧
    Prov true [] [.oplus (.bang A) (.bang B)] (.bang (.oplus A B)) := by
  constructor
  · apply Prov.bangL
    apply Prov.modalOplusL
    · exact .oplusR1 (.bangR (modal_var (by simp)))
    · exact .oplusR2 (.bangR (modal_var (by simp)))
  · apply Prov.oplusL
    · apply Prov.bangL
      apply Prov.bangR
      exact .oplusR1 (modal_var (by simp))
    · apply Prov.bangL
      apply Prov.bangR
      exact .oplusR2 (modal_var (by simp))

private lemma bang_ex_iff (A : Formula) :
    Prov true [] [.bang (.ex A)] (.ex (.bang A)) ∧
    Prov true [] [.ex (.bang A)] (.bang (.ex A)) := by
  constructor
  · apply Prov.bangL
    apply Prov.modalExL
    change Prov true [A] [] (.ex (.bang (A.shift 1)))
    apply Prov.exR 0
    change Prov true [A] [] (.bang ((A.shift 1).subst 0 0))
    rw [shift_subst_self A 0]
    exact .bangR (modal_var (by simp))
  · apply Prov.exL
    change Prov true [] [.bang A] (.bang (.ex (A.shift 1)))
    apply Prov.bangL
    apply Prov.bangR
    apply Prov.exR 0
    rw [shift_subst_self A 0]
    exact modal_var (by simp)

private lemma bang_one_iff :
    Prov true [] [.bang .one] .one ∧ Prov true [] [.one] (.bang .one) := by
  constructor
  · apply Prov.bangL
    exact .oneR [.one]
  · apply Prov.oneL
    exact .bangR (.oneR [])

private lemma bang_zero_iff :
    Prov true [] [.bang .zero] .zero ∧ Prov true [] [.zero] (.bang .zero) := by
  constructor
  · apply Prov.bangL
    exact .modalZeroL [] [] .zero
  · exact .zeroL [] [] (.bang .zero)

private lemma bang_comonad_laws (A : Formula) :
    Prov true [] [.bang A] A ∧
    Prov true [] [.bang A] (.bang (.bang A)) ∧
    Prov true [] [.bang A] (.tensor (.bang A) (.bang A)) ∧
    Prov true [] [.bang A] .one := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .bangL (modal_var (by simp))
  · exact .bangL (.bangR (.bangR (modal_var (by simp))))
  · exact .bangL (tensorR_nil (.bangR (modal_var (by simp))) (.bangR (modal_var (by simp))))
  · exact .bangL (.oneR [A])

private lemma bang_with_iff (A B : Formula) :
    Prov true [] [.bang (.with_ A B)] (.tensor (.bang A) (.bang B)) ∧
    Prov true [] [.tensor (.bang A) (.bang B)] (.bang (.with_ A B)) := by
  constructor
  · apply Prov.bangL
    exact tensorR_nil
      (.bangR (.derelict (A := .with_ A B) (by simp) (.withL1 (.id [.with_ A B] A))))
      (.bangR (.derelict (A := .with_ A B) (by simp) (.withL2 (.id [.with_ A B] B))))
  · apply Prov.tensorL
    apply Prov.bangL
    apply Prov.bangL
    apply Prov.bangR
    exact .withR (modal_var (by simp)) (modal_var (by simp))

/-! ## Section 2: Powerset Quantale Semantics over (ℕ, +, 0) -/

private def tensorSem (S T : ℕ → Prop) : ℕ → Prop :=
  fun n => ∃ a b, S a ∧ T b ∧ a + b = n

private def insertAt (c d : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ :=
  fun x => if x < c then ρ x else if x = c then d else ρ (x - 1)

private lemma insertAt_shiftVar (c d : ℕ) (ρ : ℕ → ℕ) (x : ℕ) :
    insertAt c d ρ (shiftVar c x) = ρ x := by
  unfold insertAt shiftVar
  split_ifs <;> first | rfl | omega

private lemma insertAt_substVar (c t : ℕ) (ρ : ℕ → ℕ) (x : ℕ) :
    ρ (substVar c t x) = insertAt c (ρ t) ρ x := by
  unfold insertAt substVar
  split_ifs <;> rfl

private lemma insertAt_comm (c d e : ℕ) (ρ : ℕ → ℕ) :
    insertAt 0 e (insertAt c d ρ) = insertAt (c + 1) d (insertAt 0 e ρ) := by
  funext x
  unfold insertAt
  cases x with
  | zero => simp
  | succ k =>
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      Nat.add_sub_cancel, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    by_cases h1 : k < c
    · simp [h1]
    · by_cases h2 : k = c
      · simp [h2]
      · have hpos : ¬ (k = 0) := by omega
        simp [h1, h2, hpos]

private def eval (I : ℕ → ℕ → ℕ → Prop) (ρ : ℕ → ℕ) : Formula → (ℕ → Prop)
  | .atom p x => I p (ρ x)
  | .one => fun n => n = 0
  | .zero => fun _ => False
  | .top => fun _ => True
  | .tensor A B => tensorSem (eval I ρ A) (eval I ρ B)
  | .lolli A B => fun z => ∀ a, eval I ρ A a → eval I ρ B (z + a)
  | .oplus A B => fun n => eval I ρ A n ∨ eval I ρ B n
  | .with_ A B => fun n => eval I ρ A n ∧ eval I ρ B n
  | .bang A => fun n => eval I ρ A n ∧ n = 0
  | .ex A => fun n => ∃ d : ℕ, eval I (insertAt 0 d ρ) A n

private lemma eval_shift (I : ℕ → ℕ → ℕ → Prop) (A : Formula) :
    ∀ c d ρ n, eval I (insertAt c d ρ) (A.shift c) n ↔ eval I ρ A n := by
  induction A with
  | atom p x =>
    intro c d ρ n
    simp only [Formula.shift, eval, insertAt_shiftVar]
  | one => intro _ _ _ _; rfl
  | zero => intro _ _ _ _; rfl
  | top => intro _ _ _ _; rfl
  | tensor A B ihA ihB =>
    intro c d ρ n
    simp only [Formula.shift, eval, tensorSem, ihA c d ρ, ihB c d ρ]
  | lolli A B ihA ihB =>
    intro c d ρ n
    simp only [Formula.shift, eval, ihA c d ρ, ihB c d ρ]
  | oplus A B ihA ihB =>
    intro c d ρ n
    simp only [Formula.shift, eval, ihA c d ρ, ihB c d ρ]
  | with_ A B ihA ihB =>
    intro c d ρ n
    simp only [Formula.shift, eval, ihA c d ρ, ihB c d ρ]
  | bang A ihA =>
    intro c d ρ n
    simp only [Formula.shift, eval, ihA c d ρ]
  | ex A ihA =>
    intro c d ρ n
    simp only [Formula.shift, eval]
    constructor
    · rintro ⟨e, he⟩
      rw [insertAt_comm c d e ρ] at he
      exact ⟨e, (ihA (c + 1) d (insertAt 0 e ρ) n).mp he⟩
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      rw [insertAt_comm c d e ρ]
      exact (ihA (c + 1) d (insertAt 0 e ρ) n).mpr he

private lemma eval_subst (I : ℕ → ℕ → ℕ → Prop) (A : Formula) :
    ∀ c t ρ n, eval I ρ (A.subst c t) n ↔ eval I (insertAt c (ρ t) ρ) A n := by
  induction A with
  | atom p x =>
    intro c t ρ n
    simp only [Formula.subst, eval, insertAt_substVar]
  | one => intro _ _ _ _; rfl
  | zero => intro _ _ _ _; rfl
  | top => intro _ _ _ _; rfl
  | tensor A B ihA ihB =>
    intro c t ρ n
    simp only [Formula.subst, eval, tensorSem, ihA c t ρ, ihB c t ρ]
  | lolli A B ihA ihB =>
    intro c t ρ n
    simp only [Formula.subst, eval, ihA c t ρ, ihB c t ρ]
  | oplus A B ihA ihB =>
    intro c t ρ n
    simp only [Formula.subst, eval, ihA c t ρ, ihB c t ρ]
  | with_ A B ihA ihB =>
    intro c t ρ n
    simp only [Formula.subst, eval, ihA c t ρ, ihB c t ρ]
  | bang A ihA =>
    intro c t ρ n
    simp only [Formula.subst, eval, ihA c t ρ]
  | ex A ihA =>
    intro c t ρ n
    simp only [Formula.subst, eval]
    constructor
    · rintro ⟨e, he⟩
      have h1 := (ihA (c + 1) (t + 1) (insertAt 0 e ρ) n).mp he
      have ht : insertAt 0 e ρ (t + 1) = ρ t := by simp [insertAt]
      rw [ht, ← insertAt_comm c (ρ t) e ρ] at h1
      exact ⟨e, h1⟩
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      apply (ihA (c + 1) (t + 1) (insertAt 0 e ρ) n).mpr
      have ht : insertAt 0 e ρ (t + 1) = ρ t := by simp [insertAt]
      rw [ht, ← insertAt_comm c (ρ t) e ρ]
      exact he

private def evalLin (I : ℕ → ℕ → ℕ → Prop) (ρ : ℕ → ℕ) : List Formula → (ℕ → Prop)
  | [] => fun n => n = 0
  | A :: Δ => tensorSem (eval I ρ A) (evalLin I ρ Δ)

private lemma evalLin_append (I : ℕ → ℕ → ℕ → Prop) (ρ : ℕ → ℕ) (Δ₁ Δ₂ : List Formula) :
    ∀ n, evalLin I ρ (Δ₁ ++ Δ₂) n ↔ tensorSem (evalLin I ρ Δ₁) (evalLin I ρ Δ₂) n := by
  induction Δ₁ with
  | nil =>
    intro n
    simp only [List.nil_append, evalLin, tensorSem]
    constructor
    · intro hn; exact ⟨0, n, rfl, hn, Nat.zero_add n⟩
    · rintro ⟨a, b, rfl, hb, rfl⟩; simpa using hb
  | cons A Δ₁ ih =>
    intro n
    simp only [List.cons_append, evalLin, tensorSem]
    constructor
    · rintro ⟨a, m, ha, hm, rfl⟩
      rcases (ih m).mp hm with ⟨b, c, hb, hc, rfl⟩
      exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, Nat.add_assoc a b c⟩
    · rintro ⟨m, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
      exact ⟨a, b + c, ha, (ih (b + c)).mpr ⟨b, c, hb, hc, rfl⟩, (Nat.add_assoc a b c).symm⟩

private lemma evalLin_perm (I : ℕ → ℕ → ℕ → Prop) (ρ : ℕ → ℕ) {Δ₁ Δ₂ : List Formula}
    (hp : List.Perm Δ₁ Δ₂) : ∀ n, evalLin I ρ Δ₁ n ↔ evalLin I ρ Δ₂ n := by
  induction hp with
  | nil => intro _; rfl
  | cons A _ ih =>
    intro n
    simp only [evalLin, tensorSem, ih]
  | swap A B Δ =>
    intro n
    simp only [evalLin, tensorSem]
    constructor
    · rintro ⟨b, m, hb, ⟨a, c, ha, hc, rfl⟩, rfl⟩
      exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by omega⟩
    · rintro ⟨a, m, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
      exact ⟨b, a + c, hb, ⟨a, c, ha, hc, rfl⟩, by omega⟩
  | trans _ _ ih1 ih2 =>
    intro n
    exact (ih1 n).trans (ih2 n)

private lemma evalLin_map_shift (I : ℕ → ℕ → ℕ → Prop) (d : ℕ) (ρ : ℕ → ℕ) (Δ : List Formula) :
    ∀ n, evalLin I (insertAt 0 d ρ) (Δ.map (Formula.shift 0)) n ↔ evalLin I ρ Δ n := by
  induction Δ with
  | nil => intro _; rfl
  | cons A Δ ih =>
    intro n
    simp only [List.map_cons, evalLin, tensorSem, eval_shift, ih]

private theorem soundness {allowCut : Bool} {Γ Δ : List Formula} {C : Formula}
    (h : Prov allowCut Γ Δ C) :
    ∀ (I : ℕ → ℕ → ℕ → Prop) (ρ : ℕ → ℕ),
      (∀ A ∈ Γ, eval I ρ A 0) → ∀ n, evalLin I ρ Δ n → eval I ρ C n := by
  induction h with
  | id Γ A =>
    intro I ρ _ n ⟨a, b, ha, hb, hab⟩
    change b = 0 at hb
    subst hb
    rw [Nat.add_zero] at hab
    subst hab
    exact ha
  | exchLin hp _ ih =>
    intro I ρ hΓ n hn
    exact ih I ρ hΓ n ((evalLin_perm I ρ hp n).mpr hn)
  | modalSub hsub _ ih =>
    intro I ρ hΓ n hn
    exact ih I ρ (fun A hA => hΓ A (hsub A hA)) n hn
  | derelict hmem _ ih =>
    intro I ρ hΓ n hn
    exact ih I ρ hΓ n ⟨0, n, hΓ _ hmem, hn, Nat.zero_add n⟩
  | oneR Γ =>
    intro _ _ _ n hn
    exact hn
  | oneL _ ih =>
    intro I ρ hΓ n ⟨a, b, ha, hb, hab⟩
    change a = 0 at ha
    subst ha
    rw [Nat.zero_add] at hab
    subst hab
    exact ih I ρ hΓ b hb
  | zeroL Γ Δ C =>
    intro _ _ _ _ ⟨_, _, ha, _, _⟩
    exact False.elim ha
  | topR Γ Δ =>
    intro _ _ _ _ _
    trivial
  | tensorL _ ih =>
    intro I ρ hΓ n ⟨m, c, ⟨a, b, ha, hb, hm⟩, hc, hn⟩
    subst hm; subst hn
    exact ih I ρ hΓ (a + b + c) ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, (Nat.add_assoc a b c).symm⟩
  | tensorR _ _ ih1 ih2 =>
    intro I ρ hΓ n hn
    rcases (evalLin_append I ρ _ _ n).mp hn with ⟨a, b, ha, hb, hab⟩
    exact ⟨a, b, ih1 I ρ hΓ a ha, ih2 I ρ hΓ b hb, hab⟩
  | lolliL _ _ ih1 ih2 =>
    intro I ρ hΓ n ⟨z, m, hz, hm, hn⟩
    subst hn
    rcases (evalLin_append I ρ _ _ m).mp hm with ⟨a, c, ha, hc, hm'⟩
    subst hm'
    have hA := ih1 I ρ hΓ a ha
    have hB := hz a hA
    exact ih2 I ρ hΓ (z + (a + c)) ⟨z + a, c, hB, hc, Nat.add_assoc z a c⟩
  | lolliR _ ih =>
    intro I ρ hΓ z hz a ha
    exact ih I ρ hΓ (z + a) ⟨a, z, ha, hz, Nat.add_comm a z⟩
  | oplusL _ _ ih1 ih2 =>
    intro I ρ hΓ n ⟨a, b, ha, hb, hab⟩
    rcases ha with ha | ha
    · exact ih1 I ρ hΓ n ⟨a, b, ha, hb, hab⟩
    · exact ih2 I ρ hΓ n ⟨a, b, ha, hb, hab⟩
  | oplusR1 _ ih =>
    intro I ρ hΓ n hn
    exact Or.inl (ih I ρ hΓ n hn)
  | oplusR2 _ ih =>
    intro I ρ hΓ n hn
    exact Or.inr (ih I ρ hΓ n hn)
  | withL1 _ ih =>
    intro I ρ hΓ n ⟨a, b, ha, hb, hab⟩
    exact ih I ρ hΓ n ⟨a, b, ha.1, hb, hab⟩
  | withL2 _ ih =>
    intro I ρ hΓ n ⟨a, b, ha, hb, hab⟩
    exact ih I ρ hΓ n ⟨a, b, ha.2, hb, hab⟩
  | withR _ _ ih1 ih2 =>
    intro I ρ hΓ n hn
    exact ⟨ih1 I ρ hΓ n hn, ih2 I ρ hΓ n hn⟩
  | @exL Γ₀ Δ₀ A₀ C₀ _ ih =>
    intro I ρ hΓ n ⟨a, b, ⟨d, hd⟩, hb, hab⟩
    have hΓ' : ∀ B ∈ List.map (Formula.shift 0) Γ₀, eval I (insertAt 0 d ρ) B 0 := by
      intro B hB
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      exact (eval_shift I B₀ 0 d ρ 0).mpr (hΓ B₀ hB₀)
    have hb' := (evalLin_map_shift I d ρ _ b).mpr hb
    have hC := ih I (insertAt 0 d ρ) hΓ' n ⟨a, b, hd, hb', hab⟩
    exact (eval_shift I _ 0 d ρ n).mp hC
  | exR t _ ih =>
    intro I ρ hΓ n hn
    exact ⟨ρ t, (eval_subst I _ 0 t ρ n).mp (ih I ρ hΓ n hn)⟩
  | @bangL Γ₀ Δ₀ A₀ C₀ _ ih =>
    intro I ρ hΓ n ⟨a, b, ⟨ha, ha0⟩, hb, hab⟩
    subst ha0
    rw [Nat.zero_add] at hab
    subst hab
    have hΓ' : ∀ B ∈ A₀ :: Γ₀, eval I ρ B 0 := by
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ha
      · exact hΓ B hB
    exact ih I ρ hΓ' b hb
  | bangR _ ih =>
    intro I ρ hΓ n hn
    change n = 0 at hn
    subst hn
    exact ⟨ih I ρ hΓ 0 rfl, rfl⟩
  | @modalTensorL Γ₀ Δ₀ A₀ B₀ C₀ _ ih =>
    intro I ρ hΓ n hn
    have hAB := hΓ _ List.mem_cons_self
    rcases hAB with ⟨a, b, ha, hb, hab⟩
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    have hΓ' : ∀ D ∈ A₀ :: B₀ :: Γ₀, eval I ρ D 0 := by
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact ha
      · rcases List.mem_cons.mp hD with rfl | hD
        · exact hb
        · exact hΓ D (List.mem_cons_of_mem _ hD)
    exact ih I ρ hΓ' n hn
  | modalOplusL _ _ ih1 ih2 =>
    intro I ρ hΓ n hn
    have hAB := hΓ _ List.mem_cons_self
    rcases hAB with hA | hB
    · apply ih1 I ρ _ n hn
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hA
      · exact hΓ D (List.mem_cons_of_mem _ hD)
    · apply ih2 I ρ _ n hn
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hB
      · exact hΓ D (List.mem_cons_of_mem _ hD)
  | modalZeroL Γ Δ C =>
    intro I ρ hΓ _ _
    exact False.elim (hΓ .zero (by simp))
  | @modalExL Γ₀ Δ₀ A₀ C₀ _ ih =>
    intro I ρ hΓ n hn
    have hex := hΓ _ List.mem_cons_self
    rcases hex with ⟨d, hd⟩
    have hΓ' : ∀ B ∈ A₀ :: List.map (Formula.shift 0) Γ₀, eval I (insertAt 0 d ρ) B 0 := by
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hd
      · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact (eval_shift I B₀ 0 d ρ 0).mpr (hΓ B₀ (List.mem_cons_of_mem _ hB₀))
    have hn' := (evalLin_map_shift I d ρ _ n).mpr hn
    exact (eval_shift I _ 0 d ρ n).mp (ih I (insertAt 0 d ρ) hΓ' n hn')
  | cutLin _ _ _ ih1 ih2 =>
    intro I ρ hΓ n hn
    rcases (evalLin_append I ρ _ _ n).mp hn with ⟨a, b, ha, hb, hab⟩
    exact ih2 I ρ hΓ n ⟨a, b, ih1 I ρ hΓ a ha, hb, hab⟩
  | cutModal _ _ _ ih1 ih2 =>
    intro I ρ hΓ n hn
    have hA : eval I ρ _ 0 := ih1 I ρ hΓ 0 rfl
    apply ih2 I ρ _ n hn
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact hA
    · exact hΓ D hD

private lemma consistency_and_noncollapse :
    ¬ Prov true [] [] .zero ∧
    ¬ Prov true [] [.atom 0 0] .one ∧
    ¬ Prov true [] [.atom 0 0] (.tensor (.atom 0 0) (.atom 0 0)) ∧
    ¬ Prov true [] [.atom 0 0] (.bang (.atom 0 0)) := by
  let I₀ : ℕ → ℕ → ℕ → Prop := fun _ _ n => n = 1
  let ρ₀ : ℕ → ℕ := fun _ => 0
  have hAt : evalLin I₀ ρ₀ [.atom 0 0] 1 := ⟨1, 0, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact soundness h I₀ ρ₀ (by simp) 0 rfl
  · intro h
    have h1 := soundness h I₀ ρ₀ (by simp) 1 hAt
    exact Nat.one_ne_zero h1
  · intro h
    rcases soundness h I₀ ρ₀ (by simp) 1 hAt with ⟨a, b, ha, hb, hab⟩
    change a = 1 at ha
    change b = 1 at hb
    omega
  · intro h
    rcases soundness h I₀ ρ₀ (by simp) 1 hAt with ⟨_, h0⟩
    exact Nat.one_ne_zero h0

/-! ## Section 3: Failure of Naive Cut-Elimination -/

private abbrev pAtom : Formula := .atom 0 0
private abbrev qAtom : Formula := .atom 1 0
private abbrev trapF : Formula := .lolli .one (.tensor pAtom qAtom)

private lemma trap_provable_with_cut : Prov true [] [.bang trapF] pAtom := by
  apply Prov.bangL
  have h1 : Prov true [trapF] [] (.tensor pAtom qAtom) := by
    apply Prov.derelict (A := trapF) (by simp)
    exact .lolliL (Δ₁ := []) (Δ₂ := []) (.oneR [trapF]) (.id [trapF] (.tensor pAtom qAtom))
  have h2 : Prov true [.tensor pAtom qAtom, trapF] [] pAtom := by
    apply Prov.modalTensorL
    exact modal_var (by simp)
  exact .cutModal rfl h1 h2

private def wt : Formula → Int
  | .atom 0 0 => 1
  | .atom 1 0 => -1
  | _ => 0

private def wtList : List Formula → Int
  | [] => 0
  | A :: Δ => wt A + wtList Δ

private lemma wtList_append (Δ₁ Δ₂ : List Formula) :
    wtList (Δ₁ ++ Δ₂) = wtList Δ₁ + wtList Δ₂ := by
  induction Δ₁ with
  | nil => simp [wtList]
  | cons A Δ₁ ih =>
    simp only [List.cons_append, wtList, ih, Int.add_assoc]

private lemma wtList_perm {Δ₁ Δ₂ : List Formula} (hp : List.Perm Δ₁ Δ₂) :
    wtList Δ₁ = wtList Δ₂ := by
  induction hp with
  | nil => rfl
  | cons A _ ih => simp [wtList, ih]
  | swap A B Δ =>
    simp only [wtList]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def AllowedGamma (A : Formula) : Prop :=
  A = trapF

private def AllowedDelta (A : Formula) : Prop :=
  A = .bang trapF ∨ A = trapF ∨ A = .tensor pAtom qAtom ∨ A = pAtom ∨ A = qAtom

private def AllowedGoal (C : Formula) : Prop :=
  C = pAtom ∨ C = .one

private lemma cutfree_weight_invariant {Γ Δ : List Formula} {C : Formula}
    (h : Prov false Γ Δ C) :
    (∀ A ∈ Γ, AllowedGamma A) →
    (∀ A ∈ Δ, AllowedDelta A) →
    AllowedGoal C →
    wtList Δ = wt C := by
  induction h with
  | id Γ A =>
    intro _ _ _
    simp [wtList]
  | exchLin hp _ ih =>
    intro hΓ hΔ hC
    rw [← wtList_perm hp]
    exact ih hΓ (fun A hA => hΔ A (hp.subset hA)) hC
  | modalSub hsub _ ih =>
    intro hΓ hΔ hC
    exact ih (fun A hA => hΓ A (hsub A hA)) hΔ hC
  | @derelict _ Δ₀ A₀ _ hmem _ ih =>
    intro hΓ hΔ hC
    have hA : A₀ = trapF := hΓ _ hmem
    have hΔ' : ∀ B ∈ A₀ :: Δ₀, AllowedDelta B := by
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact Or.inr (Or.inl hA)
      · exact hΔ B hB
    have hwt := ih hΓ hΔ' hC
    simp only [wtList, hA, wt, trapF, Int.zero_add] at hwt
    exact hwt
  | oneR Γ =>
    intro _ _ _
    rfl
  | oneL _ _ =>
    intro _ hΔ _
    have h := hΔ .one (by simp)
    rcases h with h | h | h | h | h <;> cases h
  | zeroL _ _ _ =>
    intro _ hΔ _
    have h := hΔ .zero (by simp)
    rcases h with h | h | h | h | h <;> cases h
  | topR _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | @tensorL Γ₀ Δ₀ A₀ B₀ C₀ _ ih =>
    intro hΓ hΔ hC
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h
    · cases h
    · cases h
    · cases h
      have hΔ' : ∀ B ∈ pAtom :: qAtom :: Δ₀, AllowedDelta B := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases List.mem_cons.mp hB with rfl | hB
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact hΔ B (List.mem_cons_of_mem _ hB)
      have hwt := ih hΓ hΔ' hC
      simp only [wtList, wt, pAtom, qAtom] at hwt ⊢
      omega
    · cases h
    · cases h
  | tensorR _ _ _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | @lolliL Γ₀ Δ₁ Δ₂ A₀ B₀ C₀ _ _ ih1 ih2 =>
    intro hΓ hΔ hC
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h
    · cases h
    · cases h
      have hΔ₁ : ∀ B ∈ Δ₁, AllowedDelta B := fun B hB =>
        hΔ B (List.mem_cons_of_mem _ (List.mem_append_left _ hB))
      have hΔ₂ : ∀ B ∈ .tensor pAtom qAtom :: Δ₂, AllowedDelta B := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact hΔ B (List.mem_cons_of_mem _ (List.mem_append_right _ hB))
      have h1 := ih1 hΓ hΔ₁ (Or.inr rfl)
      have h2 := ih2 hΓ hΔ₂ hC
      simp only [wtList, wtList_append, wt] at h1 h2 ⊢
      omega
    · cases h
    · cases h
    · cases h
  | lolliR _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | oplusL _ _ _ _ =>
    intro _ hΔ _
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h <;> cases h
  | oplusR1 _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | oplusR2 _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | withL1 _ _ =>
    intro _ hΔ _
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h <;> cases h
  | withL2 _ _ =>
    intro _ hΔ _
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h <;> cases h
  | withR _ _ _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | exL _ _ =>
    intro _ hΔ _
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h <;> cases h
  | exR _ _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | @bangL Γ₀ Δ₀ A₀ C₀ _ ih =>
    intro hΓ hΔ hC
    have h := hΔ _ List.mem_cons_self
    rcases h with h | h | h | h | h
    · cases h
      have hΓ' : ∀ B ∈ trapF :: Γ₀, AllowedGamma B := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · rfl
        · exact hΓ B hB
      have hΔ' : ∀ B ∈ Δ₀, AllowedDelta B := fun B hB =>
        hΔ B (List.mem_cons_of_mem _ hB)
      have hwt := ih hΓ' hΔ' hC
      simp only [wtList, wt, Int.zero_add]
      exact hwt
    · cases h
    · cases h
    · cases h
    · cases h
  | bangR _ _ =>
    intro _ _ hC
    rcases hC with h | h <;> cases h
  | modalTensorL _ _ =>
    intro hΓ _ _
    have h := hΓ _ List.mem_cons_self
    cases h
  | modalOplusL _ _ _ _ =>
    intro hΓ _ _
    have h := hΓ _ List.mem_cons_self
    cases h
  | modalZeroL _ _ _ =>
    intro hΓ _ _
    have h := hΓ .zero (by simp)
    cases h
  | modalExL _ _ =>
    intro hΓ _ _
    have h := hΓ _ List.mem_cons_self
    cases h
  | cutLin hcut _ _ _ _ => cases hcut
  | cutModal hcut _ _ _ _ => cases hcut

private lemma trap_not_provable_cutfree : ¬ Prov false [] [.bang trapF] pAtom := by
  intro h
  have hwt := cutfree_weight_invariant h (by simp) (by
    intro A hA
    rcases List.mem_singleton.mp hA with rfl
    exact Or.inl rfl) (Or.inl rfl)
  simp [wtList, wt, pAtom] at hwt

end OMA.S_mo_287155.Proof

theorem OMA.solution : type_of% @OMA.S_mo_287155.main := by
  refine ⟨?_, OMA.S_mo_287155.Proof.consistency_and_noncollapse,
    OMA.S_mo_287155.Proof.trap_provable_with_cut,
    OMA.S_mo_287155.Proof.trap_not_provable_cutfree⟩
  intro A B
  exact ⟨OMA.S_mo_287155.Proof.bang_tensor_iff A B,
    OMA.S_mo_287155.Proof.bang_oplus_iff A B,
    OMA.S_mo_287155.Proof.bang_ex_iff A,
    OMA.S_mo_287155.Proof.bang_one_iff,
    OMA.S_mo_287155.Proof.bang_zero_iff,
    OMA.S_mo_287155.Proof.bang_comonad_laws A,
    OMA.S_mo_287155.Proof.bang_with_iff A B⟩
