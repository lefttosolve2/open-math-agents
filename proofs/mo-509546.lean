import OMAStatements.S_mo_509546

/-!
# Proof of mo-509546: Hyperdoctrinal Semantics, Topos Semantics, and Completeness (rKP vs Strong Löb)

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) establishing:
1. Section 1: Basic Heyting algebra laws (distributivity, monotonicity, modus ponens) and
   universal properties of the Esakia–Jibladze–Pataraia modality (`mHC`, normality, maximality).
2. Section 2: General soundness `ValidatesMHC H op → ValidatesSLob H op → ValidatesRKP H` on any
   (not necessarily complete) Heyting algebra `H`, and the Esakia–Jibladze–Pataraia equivalence
   `ValidatesRKP H ↔ ValidatesSLob H op ↔ (∃ □, ValidatesMHC H □ ∧ ValidatesSLob H □)`.
3. Section 3: Positive non-degenerate witness `heytingH3` (strictly non-Boolean, strictly
   non-trivial EJP modality, validates both `rKP` and `slöb`).
4. Section 4: Negative separation witness `alexNatCHA` (constructive complete Heyting algebra
   with `ejpBox ⊥ = ⊥`, failing `rKP` and admitting no `mHC` + `slöb` modality).
-/

namespace OMA.P_mo_509546

open OMA.S_mo_509546

/-! ### Section 1: Heyting Algebra Lemmas & Universal `mHC` Modality -/

private theorem le_himp_self (H : HeytingAlg) (a b : H.Carrier) :
    H.le b (H.himp a b) :=
  (H.himp_adj).mp (H.inf_le_left b a)

private theorem mp_le (H : HeytingAlg) (a b : H.Carrier) :
    H.le (H.inf (H.himp a b) a) b :=
  (H.himp_adj).mpr (H.le_refl (H.himp a b))

private theorem inf_comm_le (H : HeytingAlg) (a b : H.Carrier) :
    H.le (H.inf a b) (H.inf b a) :=
  H.le_inf (H.inf_le_right a b) (H.inf_le_left a b)

private theorem inf_mono (H : HeytingAlg) {a₁ a₂ b₁ b₂ : H.Carrier}
    (ha : H.le a₁ a₂) (hb : H.le b₁ b₂) :
    H.le (H.inf a₁ b₁) (H.inf a₂ b₂) :=
  H.le_inf (H.le_trans (H.inf_le_left a₁ b₁) ha) (H.le_trans (H.inf_le_right a₁ b₁) hb)

private theorem sup_mono (H : HeytingAlg) {a₁ a₂ b₁ b₂ : H.Carrier}
    (ha : H.le a₁ a₂) (hb : H.le b₁ b₂) :
    H.le (H.sup a₁ b₁) (H.sup a₂ b₂) :=
  H.sup_le (H.le_trans ha (H.le_sup_left a₂ b₂)) (H.le_trans hb (H.le_sup_right a₂ b₂))

private theorem himp_mono_right (H : HeytingAlg) (q : H.Carrier) {a b : H.Carrier}
    (hab : H.le a b) : H.le (H.himp q a) (H.himp q b) :=
  (H.himp_adj).mp (H.le_trans (mp_le H q a) hab)

private theorem inf_sup_distrib_le (H : HeytingAlg) (c a b : H.Carrier) :
    H.le (H.inf c (H.sup a b)) (H.sup (H.inf c a) (H.inf c b)) := by
  apply H.le_trans (inf_comm_le H c (H.sup a b))
  apply (H.himp_adj).mpr
  apply H.sup_le
  · apply (H.himp_adj).mp
    exact H.le_trans (inf_comm_le H a c) (H.le_sup_left (H.inf c a) (H.inf c b))
  · apply (H.himp_adj).mp
    exact H.le_trans (inf_comm_le H b c) (H.le_sup_right (H.inf c a) (H.inf c b))

private theorem sup_inf_distrib_le (H : HeytingAlg) (a b c : H.Carrier) :
    H.le (H.inf (H.sup a b) c) (H.sup (H.inf a c) (H.inf b c)) := by
  have h1 := inf_sup_distrib_le H c a b
  exact H.le_trans (inf_comm_le H (H.sup a b) c)
    (H.le_trans h1 (sup_mono H (inf_comm_le H c a) (inf_comm_le H c b)))

private theorem himp_inf_le (H : HeytingAlg) (q p r : H.Carrier) :
    H.le (H.inf (H.himp q p) (H.himp q r)) (H.himp q (H.inf p r)) := by
  apply (H.himp_adj).mp
  apply H.le_inf
  · exact H.le_trans (inf_mono H (H.inf_le_left _ _) (H.le_refl q)) (mp_le H q p)
  · exact H.le_trans (inf_mono H (H.inf_le_right _ _) (H.le_refl q)) (mp_le H q r)

theorem ejpBox_universal (H : HeytingAlg) (op : H.Carrier → H.Carrier)
    (hop : IsEJPBox H op) :
    ValidatesMHC H op ∧
    op H.top = H.top ∧
    (∀ p r : H.Carrier, op (H.inf p r) = H.inf (op p) (op r)) ∧
    (∀ op' : H.Carrier → H.Carrier,
      (∀ p q : H.Carrier, H.le (op' p) (H.sup (H.himp q p) q)) →
      ∀ p : H.Carrier, H.le (op' p) (op p)) := by
  have hMHC : ValidatesMHC H op := by
    constructor
    · intro p
      apply (hop p).2
      intro q
      exact H.le_trans (le_himp_self H q p) (H.le_sup_left (H.himp q p) q)
    · intro p q
      exact (hop p).1 q
  have hTop : op H.top = H.top :=
    H.le_antisymm (H.le_top (op H.top)) (hMHC.1 H.top)
  have hMono : ∀ {p r : H.Carrier}, H.le p r → H.le (op p) (op r) := by
    intro p r hpr
    apply (hop r).2
    intro q
    exact H.le_trans ((hop p).1 q) (sup_mono H (himp_mono_right H q hpr) (H.le_refl q))
  have hInf : ∀ p r : H.Carrier, op (H.inf p r) = H.inf (op p) (op r) := by
    intro p r
    apply H.le_antisymm
    · exact H.le_inf (hMono (H.inf_le_left p r)) (hMono (H.inf_le_right p r))
    · apply (hop (H.inf p r)).2
      intro q
      have h1 : H.le (H.inf (op p) (op r))
          (H.inf (H.sup (H.himp q p) q) (H.sup (H.himp q r) q)) :=
        inf_mono H ((hop p).1 q) ((hop r).1 q)
      have h2 : H.le (H.inf (H.sup (H.himp q p) q) (H.sup (H.himp q r) q))
          (H.sup (H.inf (H.himp q p) (H.sup (H.himp q r) q))
                 (H.inf q (H.sup (H.himp q r) q))) :=
        sup_inf_distrib_le H (H.himp q p) q (H.sup (H.himp q r) q)
      have h3 : H.le (H.inf (H.himp q p) (H.sup (H.himp q r) q))
          (H.sup (H.himp q (H.inf p r)) q) := by
        apply H.le_trans (inf_sup_distrib_le H (H.himp q p) (H.himp q r) q)
        apply H.sup_le
        · exact H.le_trans (himp_inf_le H q p r) (H.le_sup_left _ _)
        · exact H.le_trans (H.inf_le_right _ _) (H.le_sup_right _ _)
      have h4 : H.le (H.inf q (H.sup (H.himp q r) q))
          (H.sup (H.himp q (H.inf p r)) q) :=
        H.le_trans (H.inf_le_left _ _) (H.le_sup_right _ _)
      exact H.le_trans h1 (H.le_trans h2 (H.sup_le h3 h4))
  have hMax : ∀ op' : H.Carrier → H.Carrier,
      (∀ p q : H.Carrier, H.le (op' p) (H.sup (H.himp q p) q)) →
      ∀ p : H.Carrier, H.le (op' p) (op p) := by
    intro op' hop' p
    exact (hop p).2 (op' p) (hop' p)
  exact ⟨hMHC, hTop, hInf, hMax⟩

/-! ### Section 2: General Soundness (`IQC + rKP ⊆ Int(QKM)`) & EJP Equivalence -/

theorem mhc_slob_implies_rkp (H : HeytingAlg) (op : H.Carrier → H.Carrier)
    (hMHC : ValidatesMHC H op) (hSlob : ValidatesSLob H op) :
    ValidatesRKP H := by
  intro I p u hu w hw
  apply H.le_trans _ (hSlob u)
  apply (H.himp_adj).mp
  apply hu.2
  intro i
  have h1 : H.le (H.inf w (op u)) (H.inf w (H.sup (H.himp (p i) u) (p i))) :=
    inf_mono H (H.le_refl w) (hMHC.2 u (p i))
  have h2 : H.le (H.inf w (H.sup (H.himp (p i) u) (p i)))
      (H.sup (H.inf w (H.himp (p i) u)) (H.inf w (p i))) :=
    inf_sup_distrib_le H w (H.himp (p i) u) (p i)
  have h3 : H.le (H.inf w (H.himp (p i) u)) (p i) := by
    have hwu : H.le (H.inf w (H.himp (p i) u)) u :=
      H.le_trans (inf_mono H (hw i) (H.le_refl _)) (mp_le H (H.himp (p i) u) u)
    exact H.le_trans hwu (hu.1 i)
  have h4 : H.le (H.inf w (p i)) (p i) := H.inf_le_right w (p i)
  exact H.le_trans h1 (H.le_trans h2 (H.sup_le h3 h4))

theorem rkp_implies_slob_of_ejpBox (H : HeytingAlg) (op : H.Carrier → H.Carrier)
    (hop : IsEJPBox H op) (hRKP : ValidatesRKP H) :
    ValidatesSLob H op := by
  intro a
  let p : Option H.Carrier → H.Carrier
    | none => H.himp (op a) a
    | some q => H.sup (H.himp q a) q
  have hpGLB : IsGLB H p a := by
    constructor
    · intro i
      cases i with
      | none => exact le_himp_self H (op a) a
      | some q => exact H.le_trans (le_himp_self H q a) (H.le_sup_left (H.himp q a) q)
    · intro z hz
      have hz1 : H.le z (H.himp (op a) a) := hz none
      have hz2 : H.le z (op a) := (hop a).2 z (fun q => hz (some q))
      exact H.le_trans (H.le_inf hz1 hz2) (mp_le H (op a) a)
  apply hRKP p a hpGLB (H.himp (op a) a)
  intro i
  cases i with
  | none =>
    apply (H.himp_adj).mp
    exact H.le_trans (inf_comm_le H (H.himp (op a) a) (H.himp (H.himp (op a) a) a))
      (mp_le H (H.himp (op a) a) a)
  | some q =>
    apply (H.himp_adj).mp
    have hqa : H.le (H.himp (H.sup (H.himp q a) q) a) a := by
      have h1 : H.le (H.himp (H.sup (H.himp q a) q) a) (H.himp (H.himp q a) a) := by
        apply (H.himp_adj).mp
        exact H.le_trans (inf_mono H (H.le_refl _) (H.le_sup_left (H.himp q a) q))
          (mp_le H (H.sup (H.himp q a) q) a)
      have h2 : H.le (H.himp (H.sup (H.himp q a) q) a) (H.himp q a) := by
        apply (H.himp_adj).mp
        exact H.le_trans (inf_mono H (H.le_refl _) (H.le_sup_right (H.himp q a) q))
          (mp_le H (H.sup (H.himp q a) q) a)
      exact H.le_trans (H.le_inf h1 h2) (mp_le H (H.himp q a) a)
    exact H.le_trans (H.inf_le_right _ _) hqa

theorem ejp_equivalence (H : HeytingAlg) (op : H.Carrier → H.Carrier)
    (hop : IsEJPBox H op) :
    (ValidatesRKP H ↔ ValidatesSLob H op) ∧
    (ValidatesRKP H ↔ ∃ box : H.Carrier → H.Carrier,
      ValidatesMHC H box ∧ ValidatesSLob H box) := by
  have hMHC := (ejpBox_universal H op hop).1
  constructor
  · exact ⟨rkp_implies_slob_of_ejpBox H op hop, mhc_slob_implies_rkp H op hMHC⟩
  · constructor
    · intro hRKP
      exact ⟨op, hMHC, rkp_implies_slob_of_ejpBox H op hop hRKP⟩
    · rintro ⟨box, hboxM, hboxS⟩
      exact mhc_slob_implies_rkp H box hboxM hboxS

/-! ### Section 3: Positive Non-Degenerate Witness (`heytingH3`) -/

theorem h3_nonBoolean :
    heytingH3.sup .mid (heytingH3.himp .mid .bot) ≠ .top := by
  intro h
  cases h

theorem h3_isEJPBox : IsEJPBox heytingH3 h3Box := by
  intro p
  constructor
  · intro q
    cases p <;> cases q <;> trivial
  · intro w hw
    cases p
    · exact hw .mid
    · cases w <;> trivial
    · cases w <;> trivial

theorem h3_box_nontrivial : h3Box .bot ≠ .bot ∧ h3Box .bot ≠ .top :=
  ⟨by decide, by decide⟩

theorem h3_validatesSLob : ValidatesSLob heytingH3 h3Box := by
  intro a
  cases a <;> trivial

theorem h3_validatesRKP : ValidatesRKP heytingH3 :=
  ((ejp_equivalence heytingH3 h3Box h3_isEJPBox).1).mpr h3_validatesSLob

/-! ### Section 4: Negative Separation Witness (`alexNatCHA`) -/

theorem alexNat_isEJPBox : IsEJPBox alexNatCHA.toHeytingAlg (ejpBox alexNatCHA) :=
  fun p => alexNatCHA.isGLB_iInf (fun q => alexNatCHA.sup (alexNatCHA.himp q p) q)

theorem alexNat_box_bot : ejpBox alexNatCHA alexNatCHA.bot = alexNatCHA.bot := by
  apply alexNatCHA.le_antisymm
  · intro n hn
    let q : UpNat := ⟨fun k => n + 1 ≤ k, fun hle hk => Nat.le_trans hk hle⟩
    have hq := hn q
    cases hq with
    | inl hne =>
      exact hne (n + 1) (Nat.le_succ n) (Nat.le_refl (n + 1))
    | inr hle =>
      exact Nat.not_succ_le_self n hle
  · exact alexNatCHA.bot_le _

theorem alexNat_not_slob : ¬ ValidatesSLob alexNatCHA.toHeytingAlg (ejpBox alexNatCHA) := by
  intro hSlob
  have h0 := hSlob alexNatCHA.bot 0
  rw [alexNat_box_bot] at h0
  exact h0 (fun _ _ h => h)

theorem alexNat_not_rkp : ¬ ValidatesRKP alexNatCHA.toHeytingAlg := by
  intro hRKP
  exact alexNat_not_slob (((ejp_equivalence alexNatCHA.toHeytingAlg (ejpBox alexNatCHA)
    alexNat_isEJPBox).1).mp hRKP)

theorem alexNat_no_km_modality :
    ¬ ∃ box : UpNat → UpNat,
      ValidatesMHC alexNatCHA.toHeytingAlg box ∧
      ValidatesSLob alexNatCHA.toHeytingAlg box := by
  intro hEx
  exact alexNat_not_rkp (((ejp_equivalence alexNatCHA.toHeytingAlg (ejpBox alexNatCHA)
    alexNat_isEJPBox).2).mpr hEx)

end OMA.P_mo_509546

theorem OMA.solution : type_of% @OMA.S_mo_509546.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_509546.ejpBox_universal
  · exact OMA.P_mo_509546.mhc_slob_implies_rkp
  · exact OMA.P_mo_509546.ejp_equivalence
  · exact ⟨OMA.P_mo_509546.h3_nonBoolean, OMA.P_mo_509546.h3_isEJPBox,
      OMA.P_mo_509546.h3_box_nontrivial, OMA.P_mo_509546.h3_validatesRKP,
      OMA.P_mo_509546.h3_validatesSLob⟩
  · exact ⟨OMA.P_mo_509546.alexNat_isEJPBox, OMA.P_mo_509546.alexNat_box_bot,
      OMA.P_mo_509546.alexNat_not_rkp, OMA.P_mo_509546.alexNat_no_km_modality⟩
