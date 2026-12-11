import OMAStatements.S_mo_435287

/-!
# Constructive Proof of MO-435287: Self-Referential Quinean Proof of Löb's Theorem

This file proves `OMA.S_mo_435287.main` completely constructively (zero extra imports,
zero `Classical.choice`, zero axioms).
-/

namespace OMA.P_mo_435287

open OMA.S_mo_435287

/-! ## Part 1: Syntactic impossibility of literal self-inclusion -/

private def stdCodeFormula : ArithFormula → Nat
  | ArithFormula.atom n => n + 1
  | ArithFormula.bot => 1
  | ArithFormula.imp φ ψ => stdCodeFormula φ + stdCodeFormula ψ + 1
  | ArithFormula.prf c n => c + n + 1
  | ArithFormula.box φ => stdCodeFormula φ + 1

private def stdCodeProof : List ArithFormula → Nat
  | [] => 1
  | φ :: ps => stdCodeFormula φ + stdCodeProof ps + 1

private lemma stdCodeProof_gt_mem :
    ∀ (p : List ArithFormula) (φ : ArithFormula),
      φ ∈ p → stdCodeFormula φ < stdCodeProof p
  | [], _, h => by cases h
  | ψ :: ps, φ, h => by
      cases h with
      | head =>
          exact Nat.lt_succ_of_le (Nat.le_add_right (stdCodeFormula ψ) (stdCodeProof ps))
      | tail _ hmem =>
          have ih := stdCodeProof_gt_mem ps φ hmem
          exact Nat.lt_trans ih
            (Nat.lt_succ_of_le (Nat.le_add_left (stdCodeProof ps) (stdCodeFormula ψ)))

private def stdCoding : MonotoneCoding where
  codeFormula := stdCodeFormula
  codeProof := stdCodeProof
  prf_gt_arg := fun c n => Nat.lt_succ_of_le (Nat.le_add_left n c)
  proof_gt_mem := stdCodeProof_gt_mem

private lemma part1_syntactic_impossibility :
    Nonempty MonotoneCoding ∧
    ∀ (M : MonotoneCoding) (C : ArithFormula) (p : List ArithFormula),
      ArithFormula.prf (M.codeFormula C) (M.codeProof p) ∉ p := by
  refine ⟨⟨stdCoding⟩, fun M C p hmem => ?_⟩
  have h1 : M.codeProof p < M.codeFormula (ArithFormula.prf (M.codeFormula C) (M.codeProof p)) :=
    M.prf_gt_arg (M.codeFormula C) (M.codeProof p)
  have h2 : M.codeFormula (ArithFormula.prf (M.codeFormula C) (M.codeProof p)) < M.codeProof p :=
    M.proof_gt_mem p (ArithFormula.prf (M.codeFormula C) (M.codeProof p)) hmem
  exact Nat.lt_irrefl (M.codeProof p) (Nat.lt_trans h1 h2)

/-! ## Part 2: K4 soundness and failure of the unguarded Quinean template -/

private lemma forces_dne (F : KripkeFrame) (V : Nat → F.W → Prop) (hV : IsClassicalVal F V) :
    ∀ (φ : ModalFormula) (w : F.W), ¬¬forces F V w φ → forces F V w φ
  | ModalFormula.atom n, w, h =>
      match hV n w with
      | Or.inl hp => hp
      | Or.inr hnp => False.elim (h hnp)
  | ModalFormula.bot, _, h => h id
  | ModalFormula.imp _ ψ, w, h =>
      fun hp => forces_dne F V hV ψ w (fun hnq => h (fun hpq => hnq (hpq hp)))
  | ModalFormula.box φ, _, h =>
      fun u hwu => forces_dne F V hV φ u (fun hnp => h (fun hall => hnp (hall u hwu)))

private lemma provK4With_sound (F : KripkeFrame) (V : Nat → F.W → Prop)
    (hT : F.IsTransitive) (hV : IsClassicalVal F V)
    (Γ : ModalFormula → Prop) (hΓ : ∀ φ, Γ φ → ∀ w : F.W, forces F V w φ) :
    ∀ {φ : ModalFormula}, ProvK4With Γ φ → ∀ w : F.W, forces F V w φ := by
  intro φ hderiv
  induction hderiv with
  | ax_global h =>
      intro w
      exact hΓ _ h w
  | ax_k _ _ =>
      intro _ hp _
      exact hp
  | ax_s _ _ _ =>
      intro _ hpqr hpq hp
      exact hpqr hp (hpq hp)
  | ax_efq ψ =>
      intro w hnn
      exact forces_dne F V hV ψ w hnn
  | ax_dist _ _ =>
      intro _ hpq hp u hwu
      exact hpq u hwu (hp u hwu)
  | ax_four _ =>
      intro w hp u hwu v huv
      exact hp v (hT w u v hwu huv)
  | mp _ _ ih1 ih2 =>
      intro w
      exact ih1 w (ih2 w)
  | nec _ ih =>
      intro _ u _
      exact ih u

private lemma provK4_sound (F : KripkeFrame) (φ : ModalFormula)
    (hT : F.IsTransitive) (hderiv : ProvK4 φ) : ValidOnFrame F φ :=
  fun V hV w => provK4With_sound F V hT hV (fun _ => False) (fun _ h => False.elim h) hderiv w

private def reflFrame : KripkeFrame where
  W := Unit
  R := fun _ _ => True

private lemma reflFrame_trans : reflFrame.IsTransitive :=
  fun _ _ _ _ _ => trivial

private def falseVal : Nat → reflFrame.W → Prop :=
  fun _ _ => False

private lemma falseVal_classical : IsClassicalVal reflFrame falseVal :=
  fun _ _ => Or.inr id

private lemma critchUnguarded_valid (h c : Nat) :
    ∀ φ, CritchUnguardedAxioms h c φ → ∀ w : reflFrame.W, forces reflFrame falseVal w φ := by
  intro φ hφ w
  rcases hφ with rfl | rfl | rfl
  · intro h1
    exact h1 (fun hp _ _ => False.elim hp) (fun hbox => hbox () trivial)
  · exact fun hp _ _ => False.elim hp
  · exact fun hbox => hbox () trivial

private lemma part2_k4_and_unguarded_failure :
    (∀ (F : KripkeFrame) (φ : ModalFormula),
      F.IsTransitive → ProvK4 φ → ValidOnFrame F φ) ∧
    (∀ (h c : Nat),
      ¬ProvK4With (CritchUnguardedAxioms h c) (ModalFormula.atom c) ∧
      ¬ProvK4With (CritchUnguardedAxioms h c) (ModalFormula.atom h)) := by
  refine ⟨provK4_sound, fun h c => ⟨?_, ?_⟩⟩
  · intro hderiv
    exact provK4With_sound reflFrame falseVal reflFrame_trans falseVal_classical
      (CritchUnguardedAxioms h c) (critchUnguarded_valid h c) hderiv ()
  · intro hderiv
    exact provK4With_sound reflFrame falseVal reflFrame_trans falseVal_classical
      (CritchUnguardedAxioms h c) (critchUnguarded_valid h c) hderiv ()

/-! ## Part 3: Guarded Quinean template and equivalence with Löb's fixed point -/

private lemma k4_id {Γ : ModalFormula → Prop} (φ : ModalFormula) :
    ProvK4With Γ (ModalFormula.imp φ φ) :=
  ProvK4With.mp
    (ProvK4With.mp (ProvK4With.ax_s φ (ModalFormula.imp φ φ) φ)
      (ProvK4With.ax_k φ (ModalFormula.imp φ φ)))
    (ProvK4With.ax_k φ φ)

private lemma k4_swap_s {Γ : ModalFormula → Prop} {φ ψ χ : ModalFormula}
    (h1 : ProvK4With Γ (ModalFormula.imp φ (ModalFormula.imp ψ χ)))
    (h2 : ProvK4With Γ (ModalFormula.imp φ ψ)) :
    ProvK4With Γ (ModalFormula.imp φ χ) :=
  ProvK4With.mp (ProvK4With.mp (ProvK4With.ax_s φ ψ χ) h1) h2

private lemma k4_comp {Γ : ModalFormula → Prop} {φ ψ χ : ModalFormula}
    (h1 : ProvK4With Γ (ModalFormula.imp φ ψ))
    (h2 : ProvK4With Γ (ModalFormula.imp ψ χ)) :
    ProvK4With Γ (ModalFormula.imp φ χ) :=
  k4_swap_s (ProvK4With.mp (ProvK4With.ax_k (ModalFormula.imp ψ χ) φ) h2) h1

private lemma k4_box_imp {Γ : ModalFormula → Prop} {φ ψ : ModalFormula}
    (h : ProvK4With Γ (ModalFormula.imp φ ψ)) :
    ProvK4With Γ (ModalFormula.imp (ModalFormula.box φ) (ModalFormula.box ψ)) :=
  ProvK4With.mp (ProvK4With.ax_dist φ ψ) (ProvK4With.nec h)

private lemma k4_mp_intro {Γ : ModalFormula → Prop} {φ ψ : ModalFormula}
    (h : ProvK4With Γ φ) :
    ProvK4With Γ (ModalFormula.imp (ModalFormula.imp φ ψ) ψ) :=
  k4_swap_s (k4_id (ModalFormula.imp φ ψ))
    (ProvK4With.mp (ProvK4With.ax_k φ (ModalFormula.imp φ ψ)) h)

private lemma k4_iff_intro {Γ : ModalFormula → Prop} {φ ψ : ModalFormula}
    (h1 : ProvK4With Γ (ModalFormula.imp φ ψ))
    (h2 : ProvK4With Γ (ModalFormula.imp ψ φ)) :
    ProvK4With Γ (mIff φ ψ) :=
  k4_comp (k4_mp_intro h1) (k4_mp_intro h2)

private lemma lob_fixed_point_derives {Γ : ModalFormula → Prop} {C Ψ : ModalFormula}
    (hC : ProvK4With Γ (ModalFormula.imp (ModalFormula.box C) C))
    (h1 : ProvK4With Γ (ModalFormula.imp Ψ (ModalFormula.imp (ModalFormula.box Ψ) C)))
    (h2 : ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Ψ) C) Ψ)) :
    ProvK4With Γ Ψ ∧ ProvK4With Γ C := by
  have step1 : ProvK4With Γ
      (ModalFormula.imp (ModalFormula.box Ψ) (ModalFormula.box (ModalFormula.imp (ModalFormula.box Ψ) C))) :=
    k4_box_imp h1
  have step2 : ProvK4With Γ
      (ModalFormula.imp (ModalFormula.box Ψ)
        (ModalFormula.imp (ModalFormula.box (ModalFormula.box Ψ)) (ModalFormula.box C))) :=
    k4_comp step1 (ProvK4With.ax_dist (ModalFormula.box Ψ) C)
  have step3 : ProvK4With Γ (ModalFormula.imp (ModalFormula.box Ψ) (ModalFormula.box C)) :=
    k4_swap_s step2 (ProvK4With.ax_four Ψ)
  have step4 : ProvK4With Γ (ModalFormula.imp (ModalFormula.box Ψ) C) :=
    k4_comp step3 hC
  have hΨ : ProvK4With Γ Ψ := ProvK4With.mp h2 step4
  have hC_prov : ProvK4With Γ C := ProvK4With.mp step4 (ProvK4With.nec hΨ)
  exact ⟨hΨ, hC_prov⟩

private lemma guarded_quinean_derives {Γ : ModalFormula → Prop} {C Q : ModalFormula}
    (hC : ProvK4With Γ (ModalFormula.imp (ModalFormula.box C) C))
    (h1 : ProvK4With Γ (ModalFormula.imp Q (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C))))
    (h2 : ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)) Q)) :
    ProvK4With Γ Q ∧ ProvK4With Γ (ModalFormula.box C) ∧ ProvK4With Γ C := by
  have step1 : ProvK4With Γ
      (ModalFormula.imp (ModalFormula.box Q)
        (ModalFormula.box (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)))) :=
    k4_box_imp h1
  have step2 : ProvK4With Γ
      (ModalFormula.imp (ModalFormula.box Q)
        (ModalFormula.imp (ModalFormula.box (ModalFormula.box Q)) (ModalFormula.box (ModalFormula.box C)))) :=
    k4_comp step1 (ProvK4With.ax_dist (ModalFormula.box Q) (ModalFormula.box C))
  have step3 : ProvK4With Γ
      (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box (ModalFormula.box C))) :=
    k4_swap_s step2 (ProvK4With.ax_four Q)
  have step4 : ProvK4With Γ (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)) :=
    k4_comp step3 (k4_box_imp hC)
  have hQ : ProvK4With Γ Q := ProvK4With.mp h2 step4
  have hBoxC : ProvK4With Γ (ModalFormula.box C) := ProvK4With.mp step4 (ProvK4With.nec hQ)
  have hC_prov : ProvK4With Γ C := ProvK4With.mp hC hBoxC
  exact ⟨hQ, hBoxC, hC_prov⟩

private lemma part3_guarded_quinean_and_equiv :
    ∀ (Γ : ModalFormula → Prop) (C : ModalFormula),
      ProvK4With Γ (ModalFormula.imp (ModalFormula.box C) C) →
      (∀ (Ψ : ModalFormula),
        ProvK4With Γ (ModalFormula.imp Ψ (ModalFormula.imp (ModalFormula.box Ψ) C)) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Ψ) C) Ψ) →
        ProvK4With Γ Ψ ∧ ProvK4With Γ C) ∧
      (∀ (Q : ModalFormula),
        ProvK4With Γ (ModalFormula.imp Q (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C))) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)) Q) →
        ProvK4With Γ Q ∧ ProvK4With Γ (ModalFormula.box C) ∧ ProvK4With Γ C) ∧
      (∀ (Ψ Q : ModalFormula),
        ProvK4With Γ (ModalFormula.imp Ψ (ModalFormula.imp (ModalFormula.box Ψ) C)) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Ψ) C) Ψ) →
        ProvK4With Γ (ModalFormula.imp Q (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C))) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)) Q) →
        ProvK4With Γ (mIff Ψ Q)) := by
  intro Γ C hC
  refine ⟨fun Ψ h1 h2 => lob_fixed_point_derives hC h1 h2,
    fun Q h1 h2 => guarded_quinean_derives hC h1 h2,
    fun Ψ Q hΨ1 hΨ2 hQ1 hQ2 => ?_⟩
  have hΨ : ProvK4With Γ Ψ := (lob_fixed_point_derives hC hΨ1 hΨ2).1
  have hQ : ProvK4With Γ Q := (guarded_quinean_derives hC hQ1 hQ2).1
  exact k4_iff_intro
    (ProvK4With.mp (ProvK4With.ax_k Q Ψ) hQ)
    (ProvK4With.mp (ProvK4With.ax_k Ψ Q) hΨ)

/-! ## Part 4: GL soundness, strict separation K4 ⊊ GL, and Henkin's theorem in GL -/

private lemma provGLWith_sound (F : KripkeFrame) (V : Nat → F.W → Prop)
    (hT : F.IsTransitive) (hWF : F.IsConvWellFounded) (hV : IsClassicalVal F V)
    (Γ : ModalFormula → Prop) (hΓ : ∀ φ, Γ φ → ∀ w : F.W, forces F V w φ) :
    ∀ {φ : ModalFormula}, ProvGLWith Γ φ → ∀ w : F.W, forces F V w φ := by
  intro φ hderiv
  induction hderiv with
  | ax_global h =>
      intro w
      exact hΓ _ h w
  | ax_k _ _ =>
      intro _ hp _
      exact hp
  | ax_s _ _ _ =>
      intro _ hpqr hpq hp
      exact hpqr hp (hpq hp)
  | ax_efq ψ =>
      intro w hnn
      exact forces_dne F V hV ψ w hnn
  | ax_dist _ _ =>
      intro _ hpq hp u hwu
      exact hpq u hwu (hp u hwu)
  | ax_four _ =>
      intro w hp u hwu v huv
      exact hp v (hT w u v hwu huv)
  | ax_lob ψ =>
      intro w h u hwu
      refine WellFounded.induction hWF (C := fun x => F.R w x → forces F V x ψ) u ?_ hwu
      intro x ih hwx
      exact h x hwx (fun z hxz => ih z hxz (hT w x z hwx hxz))
  | mp _ _ ih1 ih2 =>
      intro w
      exact ih1 w (ih2 w)
  | nec _ ih =>
      intro _ u _
      exact ih u

private lemma provGL_sound (F : KripkeFrame) (φ : ModalFormula)
    (hT : F.IsTransitive) (hWF : F.IsConvWellFounded) (hderiv : ProvGL φ) :
    ValidOnFrame F φ :=
  fun V hV w => provGLWith_sound F V hT hWF hV (fun _ => False) (fun _ h => False.elim h) hderiv w

private lemma part4_gl_separation_and_henkin :
    (∀ (F : KripkeFrame) (φ : ModalFormula),
      F.IsTransitive → F.IsConvWellFounded → ProvGL φ → ValidOnFrame F φ) ∧
    (∀ (p : Nat),
      ProvGL (ModalFormula.imp
        (ModalFormula.box (ModalFormula.imp (ModalFormula.box (ModalFormula.atom p)) (ModalFormula.atom p)))
        (ModalFormula.box (ModalFormula.atom p))) ∧
      ¬ProvK4 (ModalFormula.imp
        (ModalFormula.box (ModalFormula.imp (ModalFormula.box (ModalFormula.atom p)) (ModalFormula.atom p)))
        (ModalFormula.box (ModalFormula.atom p)))) ∧
    (∀ (Γ : ModalFormula → Prop) (H C : ModalFormula),
      ProvGLWith Γ (ModalFormula.imp (ModalFormula.box H) H) →
      ProvGLWith Γ H ∧
      (ProvGLWith Γ (ModalFormula.imp H (ModalFormula.box C)) →
       ProvGLWith Γ (ModalFormula.imp (ModalFormula.box C) C) →
       ProvGLWith Γ C)) := by
  refine ⟨provGL_sound, fun p => ⟨ProvGLWith.ax_lob (ModalFormula.atom p), ?_⟩, fun Γ H C hH => ?_⟩
  · intro hderiv
    have hval := provK4_sound reflFrame _ reflFrame_trans hderiv falseVal falseVal_classical ()
    exact hval (fun _ _ hbox => hbox () trivial) () trivial
  · have hBoxH : ProvGLWith Γ (ModalFormula.box H) :=
      ProvGLWith.mp (ProvGLWith.ax_lob H) (ProvGLWith.nec hH)
    have hH_prov : ProvGLWith Γ H := ProvGLWith.mp hH hBoxH
    exact ⟨hH_prov, fun hHC hCC => ProvGLWith.mp hCC (ProvGLWith.mp hHC hH_prov)⟩

end OMA.P_mo_435287

theorem OMA.solution : type_of% @OMA.S_mo_435287.main :=
  ⟨OMA.P_mo_435287.part1_syntactic_impossibility,
   OMA.P_mo_435287.part2_k4_and_unguarded_failure,
   OMA.P_mo_435287.part3_guarded_quinean_and_equiv,
   OMA.P_mo_435287.part4_gl_separation_and_henkin⟩
