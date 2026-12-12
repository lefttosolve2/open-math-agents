import OMAStatements.S_mo_237790
import Mathlib
/-- Löb's argument in Hilbert style for the derivability conditions; non-provability by soundness for small Kripke frames (non-transitive chain, reflexive point, finite strict chains for GL) and two non-normal valuations. -/
theorem OMA.solution : type_of% @OMA.S_mo_237790.main := by
  open OMA.S_mo_237790 in
  -- generic soundness
  have sound : ∀ (W : Type) (E : Form → W → Prop),
      (∀ w, E Form.bot w ↔ False) →
      (∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w)) →
      ∀ (nec : Bool) (ax : Form → Prop),
      (nec = true → ∀ φ, (∀ w, E φ w) → ∀ w, E (Form.box φ) w) →
      (∀ φ, ax φ → ∀ w, E φ w) → ∀ φ, Prov nec ax φ → ∀ w, E φ w := by
    intro W E hb hi nec ax hnec hax φ hP
    induction hP with
    | ax_rule h => exact hax _ h
    | pl1 => intro w; simp only [hi]; exact fun a _ => a
    | pl2 => intro w; simp only [hi]; exact fun f g a => f a (g a)
    | pl3 => intro w; simp only [hi, hb]; exact fun h => Classical.byContradiction h
    | mp _ _ ih1 ih2 => intro w; exact (hi _ _ w).1 (ih1 w) (ih2 w)
    | nec_rule hn _ ih => exact hnec hn _ ih
  have kripke : ∀ (W : Type) (R : W → W → Prop) (V : Nat → W → Prop),
      ∃ E : Form → W → Prop, (∀ w, E Form.bot w ↔ False) ∧ (∀ n w, E (Form.atom n) w ↔ V n w) ∧
        (∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w)) ∧
        (∀ a w, E (Form.box a) w ↔ ∀ u, R w u → E a u) := fun W R V =>
    ⟨fun φ => Form.rec (motive := fun _ => W → Prop) (fun _ => False) (fun n w => V n w)
      (fun _ _ ea eb w => ea w → eb w) (fun _ ea w => ∀ u, R w u → ea u) φ,
      fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have satP : ∀ ax : Form → Prop, (∀ φ, isAxiomK φ → ax φ) → (∀ φ, isAxiom4 φ → ax φ) →
      satisfiesLobDerivability (Prov true ax) := by
    intro ax hK h4
    exact ⟨fun _ _ => Prov.pl1, fun _ _ _ => Prov.pl2, fun _ => Prov.pl3,
      fun _ _ h1 h2 => Prov.mp h1 h2, fun _ h => Prov.nec_rule rfl h,
      fun a b => Prov.ax_rule (hK _ ⟨a, b, rfl⟩), fun a => Prov.ax_rule (h4 _ ⟨a, rfl⟩)⟩
  have lob : ∀ (T : Form → Prop), satisfiesLobDerivability T →
      ∀ φ ψ : Form,
        T (Form.imp φ (Form.imp (Form.box φ) ψ)) →
        T (Form.imp (Form.imp (Form.box φ) ψ) φ) →
        T (Form.imp (Form.box ψ) ψ) →
        T ψ := by
    intro T hT φ ψ hφ1 hφ2 hψ
    obtain ⟨h1, h2, -, hmp, hnec, hK, h4⟩ := hT
    have syl : ∀ A B C, T (Form.imp A B) → T (Form.imp B C) → T (Form.imp A C) :=
      fun A B C hAB hBC => hmp _ _ (hmp _ _ (h2 A B C) (hmp _ _ (h1 _ A) hBC)) hAB
    have scomb : ∀ A B C, T (Form.imp A (Form.imp B C)) → T (Form.imp A B) → T (Form.imp A C) :=
      fun A B C h g => hmp _ _ (hmp _ _ (h2 A B C) h) g
    have a2 := hmp _ _ (hK φ (Form.imp (Form.box φ) ψ)) (hnec _ hφ1)
    have a4 := syl _ _ _ a2 (hK (Form.box φ) ψ)
    have a5 := scomb _ _ _ a4 (h4 φ)
    have a6 := syl _ _ _ a5 hψ
    have a7 := hmp _ _ hφ2 a6
    exact hmp _ _ a6 (hnec _ a7)
  -- Kripke validity of K and 4
  have kK : ∀ (W : Type) (R : W → W → Prop) (E : Form → W → Prop),
      (∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w)) →
      (∀ a w, E (Form.box a) w ↔ ∀ u, R w u → E a u) →
      ∀ φ, isAxiomK φ → ∀ w, E φ w := by
    rintro W R E hi hbx _ ⟨a, b, rfl⟩ w
    simp only [hi, hbx]
    exact fun h1 h2 u hu => h1 u hu (h2 u hu)
  have k4 : ∀ (W : Type) (R : W → W → Prop) (E : Form → W → Prop),
      (∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w)) →
      (∀ a w, E (Form.box a) w ↔ ∀ u, R w u → E a u) →
      (∀ x y z, R x y → R y z → R x z) →
      ∀ φ, isAxiom4 φ → ∀ w, E φ w := by
    rintro W R E hi hbx htr _ ⟨a, rfl⟩ w
    simp only [hi, hbx]
    exact fun h u hu v hv => h v (htr _ _ _ hu hv)
  have knec : ∀ (W : Type) (R : W → W → Prop) (E : Form → W → Prop),
      (∀ a w, E (Form.box a) w ↔ ∀ u, R w u → E a u) →
      (true = true → ∀ φ, (∀ w, E φ w) → ∀ w, E (Form.box φ) w) := by
    intro W R E hbx _ φ h w
    rw [hbx]; exact fun u _ => h u
  -- finite strict chain model for GL
  have chain : ∀ n : Nat, ∃ E : Form → Nat → Prop,
      (∀ w, E Form.bot w ↔ False) ∧
      (∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w)) ∧
      (true = true → ∀ φ, (∀ w, E φ w) → ∀ w, E (Form.box φ) w) ∧
      (∀ φ, axGLn (n + 1) φ → ∀ w, E φ w) ∧
      (∀ φ, axGL φ → ∀ w, E φ w) ∧
      ¬ E (boxIter n Form.bot) 0 := by
    intro n
    obtain ⟨E, hb, -, hi, hbx⟩ := kripke Nat (fun w u => w < u ∧ u ≤ n) (fun _ _ => False)
    have hGL : ∀ φ, isAxiomGL φ → ∀ w, E φ w := by
      rintro _ ⟨a, rfl⟩ w
      simp only [hi, hbx]
      intro H
      have : ∀ d u, n - u = d → w < u ∧ u ≤ n → E a u := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro u hd hu
          exact H u hu fun v hv => ih (n - v) (by omega) v rfl ⟨by omega, hv.2⟩
      exact fun u hu => this _ u rfl hu
    have hGLall : ∀ φ, axGL φ → ∀ w, E φ w := by
      rintro φ (h | h | h)
      · exact kK _ _ E hi hbx φ h
      · exact k4 _ _ E hi hbx (fun x y z h1 h2 => ⟨by omega, h2.2⟩) φ h
      · exact hGL φ h
    have hup : ∀ k w, n < w + k → w ≤ n → E (boxIter k Form.bot) w := by
      intro k
      induction k with
      | zero => intro w h1 h2; omega
      | succ k ih =>
        intro w h1 _
        show E (Form.box (boxIter k Form.bot)) w
        rw [hbx]
        exact fun u hu => ih u (by omega) hu.2
    have hdown : ∀ k, k ≤ n → ¬ E (boxIter k Form.bot) (n - k) := by
      intro k
      induction k with
      | zero => intro _; simp only [boxIter, hb]; exact id
      | succ k ih =>
        intro hk h
        change E (Form.box (boxIter k Form.bot)) (n - (k + 1)) at h
        rw [hbx] at h
        exact ih (by omega) (h (n - k) ⟨by omega, by omega⟩)
    refine ⟨E, hb, hi, knec _ _ E hbx, ?_, hGLall, ?_⟩
    · rintro φ (h | rfl)
      · exact hGLall φ h
      · intro w
        by_cases hw : w ≤ n
        · exact hup (n + 1) w (by omega) hw
        · show E (Form.box (boxIter n Form.bot)) w
          rw [hbx]
          intro u hu; omega
    · have := hdown n le_rfl
      simpa using this
  refine ⟨lob, fun T hT γ h1 h2 h3 => lob T hT γ Form.bot h1 h2 h3, ⟨satP axK4
    (fun φ h => Or.inl h) (fun φ h => Or.inr h), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT φ hP
    obtain ⟨h1, h2, h3, hmp, hnec, hK, h4⟩ := hT
    induction hP with
    | ax_rule h =>
      rcases h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · exact hK a b
      · exact h4 a
    | pl1 => exact h1 _ _
    | pl2 => exact h2 _ _ _
    | pl3 => exact h3 _
    | mp _ _ ih1 ih2 => exact hmp _ _ ih1 ih2
    | nec_rule _ _ ih => exact hnec _ ih
  · -- non-transitive chain 0 → 1 → 2
    intro hP
    obtain ⟨E, hb, ha, hi, hbx⟩ := kripke Nat (fun w u => u = w + 1) (fun _ u => u = 1)
    have := sound Nat E hb hi true isAxiomK (knec _ _ E hbx) (kK _ _ E hi hbx) _ hP 0
    simp only [hi, hbx, ha] at this
    have h2 := this (fun u hu => by omega) 1 rfl 2 rfl
    omega
  · -- non-normal valuation: □ψ true for two fixed formulas or when ψ is true
    intro hP
    let E : Form → Unit → Prop := fun φ => Form.rec (motive := fun _ => Unit → Prop)
      (fun _ => False) (fun n _ => n = 0) (fun _ _ ea eb w => ea w → eb w)
      (fun ψ eψ w => ψ = Form.atom 0 ∨ ψ = Form.imp (Form.atom 0) (Form.atom 1) ∨ eψ w) φ
    have hb : ∀ w, E Form.bot w ↔ False := fun _ => Iff.rfl
    have hi : ∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w) := fun _ _ _ => Iff.rfl
    have hbx : ∀ a w, E (Form.box a) w ↔
        (a = Form.atom 0 ∨ a = Form.imp (Form.atom 0) (Form.atom 1) ∨ E a w) :=
      fun _ _ => Iff.rfl
    have ha : ∀ n w, E (Form.atom n) w ↔ n = 0 := fun _ _ => Iff.rfl
    have := sound Unit E hb hi true isAxiom4
      (fun _ φ h w => (hbx φ w).2 (Or.inr (Or.inr (h w))))
      (by rintro _ ⟨a, rfl⟩ w; exact fun h => (hbx _ w).2 (Or.inr (Or.inr h)))
      _ hP ()
    have h : Form.atom 1 = Form.atom 0 ∨ Form.atom 1 = Form.imp (Form.atom 0) (Form.atom 1) ∨
        (1 = 0) := this (Or.inr (Or.inl rfl)) (Or.inl rfl)
    rcases h with h | h | h
    · simp at h
    · simp at h
    · exact absurd h (by decide)
  · -- no necessitation: □ always false
    intro hP
    let E : Form → Unit → Prop := fun φ => Form.rec (motive := fun _ => Unit → Prop)
      (fun _ => False) (fun _ _ => False) (fun _ _ ea eb w => ea w → eb w)
      (fun _ _ _ => False) φ
    have hb : ∀ w, E Form.bot w ↔ False := fun _ => Iff.rfl
    have hi : ∀ a b w, E (Form.imp a b) w ↔ (E a w → E b w) := fun _ _ _ => Iff.rfl
    have hbx : ∀ a w, E (Form.box a) w ↔ False := fun _ _ => Iff.rfl
    have := sound Unit E hb hi false axK4 (fun h => absurd h (by decide))
      (by
        rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩) w
        · exact fun h => False.elim h
        · exact fun h => False.elim h)
      _ hP ()
    exact this
  · -- reflexive point refutes the GL axiom in K4
    intro hP
    obtain ⟨E, hb, ha, hi, hbx⟩ := kripke Unit (fun _ _ => True) (fun _ _ => False)
    have := sound Unit E hb hi true axK4 (knec _ _ E hbx)
      (by
        rintro φ (h | h)
        · exact kK _ _ E hi hbx φ h
        · exact k4 _ _ E hi hbx (fun _ _ _ _ _ => trivial) φ h)
      _ hP ()
    simp only [hi, hbx, ha] at this
    exact this (fun u _ h => h u trivial) () trivial
  · intro hP
    obtain ⟨E, hb, ha, hi, hbx⟩ := kripke Unit (fun _ _ => True) (fun _ _ => False)
    have := sound Unit E hb hi true axK4 (knec _ _ E hbx)
      (by
        rintro φ (h | h)
        · exact kK _ _ E hi hbx φ h
        · exact k4 _ _ E hi hbx (fun _ _ _ _ _ => trivial) φ h)
      _ hP ()
    simp only [hi, hbx, hb] at this
    exact this (fun h => h () trivial)
  · refine ⟨satP axGL (fun φ h => Or.inl h) (fun φ h => Or.inr (Or.inl h)), ?_, fun n => ?_⟩
    · intro hP
      obtain ⟨E, hb, hi, hn, -, hGL, -⟩ := chain 0
      exact (hb 0).1 (sound Nat E hb hi true axGL hn hGL _ hP 0)
    · obtain ⟨E, hb, hi, hn, hGLn, hGL, hfalse⟩ := chain n
      have mono : ∀ φ, Prov true axGL φ → Prov true (axGLn (n + 1)) φ := by
        intro φ hP
        induction hP with
        | ax_rule h => exact Prov.ax_rule (Or.inl h)
        | pl1 => exact Prov.pl1
        | pl2 => exact Prov.pl2
        | pl3 => exact Prov.pl3
        | mp _ _ ih1 ih2 => exact Prov.mp ih1 ih2
        | nec_rule h _ ih => exact Prov.nec_rule h ih
      have notn : ¬ Prov true (axGLn (n + 1)) (boxIter n Form.bot) := fun hP =>
        hfalse (sound Nat E hb hi true _ hn hGLn _ hP 0)
      refine ⟨satP _ (fun φ h => Or.inl (Or.inl h)) (fun φ h => Or.inl (Or.inr (Or.inl h))),
        fun hP => (hb 0).1 (sound Nat E hb hi true _ hn hGLn _ hP 0), mono, ?_,
        Prov.ax_rule (Or.inr rfl), notn, fun hP => notn (mono _ hP)⟩
      intro φ hP
      induction hP with
      | ax_rule h =>
        rcases h with h | rfl
        · exact Prov.ax_rule (Or.inl h)
        · exact Prov.nec_rule rfl (Prov.ax_rule (Or.inr rfl))
      | pl1 => exact Prov.pl1
      | pl2 => exact Prov.pl2
      | pl3 => exact Prov.pl3
      | mp _ _ ih1 ih2 => exact Prov.mp ih1 ih2
      | nec_rule h _ ih => exact Prov.nec_rule h ih
