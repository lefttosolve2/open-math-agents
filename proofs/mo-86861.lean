import OMAStatements.S_mo_86861

-- Problem: Defining $\mathbb{Z}$ in $\mathbb{Q}$
-- Upstream: formal-conjectures statements/mo-86861.lean:0 (declaration OMA.S_mo_86861.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_86861.Aux

open OMA.S_mo_86861

lemma val_rename {V U : Type} (f : V → U) (p : RPoly V) (y : U → ℚ) :
    val (MvPolynomial.rename f p) y = val p (y ∘ f) := by
  unfold val
  simp [MvPolynomial.eval₂_rename]

lemma val_mul {V : Type} (p q : RPoly V) (y : V → ℚ) : val (p * q) y = val p y * val q y := by
  unfold val; simp

lemma val_add {V : Type} (p q : RPoly V) (y : V → ℚ) : val (p + q) y = val p y + val q y := by
  unfold val; simp

lemma val_sub {V : Type} (p q : RPoly V) (y : V → ℚ) : val (p - q) y = val p y - val q y := by
  unfold val; simp

lemma val_one {V : Type} (y : V → ℚ) : val (1 : RPoly V) y = 1 := by
  unfold val; simp

lemma val_X {V : Type} (v : V) (y : V → ℚ) : val (MvPolynomial.X v : RPoly V) y = y v := by
  unfold val; simp

lemma key {V : Type} (c : Cond V) : ∃ (W : Type) (_ : Fintype W) (p : RPoly (V ⊕ W)),
    ∀ x : V → ℚ, holds c x ↔ ∃ w : W → ℚ, val p (Sum.elim x w) = 0 := by
  induction c with
  | zero p =>
    refine ⟨Empty, inferInstance, MvPolynomial.rename Sum.inl p, fun x => ?_⟩
    simp only [holds, val_rename]
    have h : ∀ w : Empty → ℚ, (Sum.elim x w ∘ Sum.inl) = x := fun w => by
      funext v; rfl
    constructor
    · intro hx; exact ⟨fun e => e.elim, by rw [h]; exact hx⟩
    · rintro ⟨w, hw⟩; rw [h] at hw; exact hw
  | nonzero q =>
    refine ⟨Unit, inferInstance,
      MvPolynomial.rename Sum.inl q * MvPolynomial.X (Sum.inr ()) - 1, fun x => ?_⟩
    simp only [holds, val_sub, val_mul, val_rename, val_X, val_one]
    have h : ∀ w : Unit → ℚ, (Sum.elim x w ∘ Sum.inl) = x := fun w => by
      funext v; rfl
    simp only [h, Sum.elim_inr]
    constructor
    · intro hx
      refine ⟨fun _ => (val q x)⁻¹, ?_⟩
      simp [hx]
    · rintro ⟨w, hw⟩ h0
      rw [h0] at hw
      simp at hw
  | conj a b iha ihb =>
    obtain ⟨Wa, ia, pa, ha⟩ := iha
    obtain ⟨Wb, ib, pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance,
      MvPolynomial.rename (Sum.map id Sum.inl) pa * MvPolynomial.rename (Sum.map id Sum.inl) pa +
      MvPolynomial.rename (Sum.map id Sum.inr) pb * MvPolynomial.rename (Sum.map id Sum.inr) pb,
      fun x => ?_⟩
    have e1 : ∀ w : Wa ⊕ Wb → ℚ, Sum.elim x w ∘ Sum.map id Sum.inl = Sum.elim x (w ∘ Sum.inl) :=
      fun w => by funext v; cases v <;> rfl
    have e2 : ∀ w : Wa ⊕ Wb → ℚ, Sum.elim x w ∘ Sum.map id Sum.inr = Sum.elim x (w ∘ Sum.inr) :=
      fun w => by funext v; cases v <;> rfl
    simp only [holds, val_add, val_mul, val_rename, e1, e2, ha, hb]
    constructor
    · rintro ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩
      refine ⟨Sum.elim wa wb, ?_⟩
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr, hwa, hwb]
    · rintro ⟨w, hw⟩
      have h1 := mul_self_nonneg (val pa (Sum.elim x (w ∘ Sum.inl)))
      have h2 := mul_self_nonneg (val pb (Sum.elim x (w ∘ Sum.inr)))
      have k1 : val pa (Sum.elim x (w ∘ Sum.inl)) * val pa (Sum.elim x (w ∘ Sum.inl)) = 0 := by
        linarith
      have k2 : val pb (Sum.elim x (w ∘ Sum.inr)) * val pb (Sum.elim x (w ∘ Sum.inr)) = 0 := by
        linarith
      exact ⟨⟨_, mul_self_eq_zero.mp k1⟩, ⟨_, mul_self_eq_zero.mp k2⟩⟩
  | disj a b iha ihb =>
    obtain ⟨Wa, ia, pa, ha⟩ := iha
    obtain ⟨Wb, ib, pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance,
      MvPolynomial.rename (Sum.map id Sum.inl) pa * MvPolynomial.rename (Sum.map id Sum.inr) pb,
      fun x => ?_⟩
    have e1 : ∀ w : Wa ⊕ Wb → ℚ, Sum.elim x w ∘ Sum.map id Sum.inl = Sum.elim x (w ∘ Sum.inl) :=
      fun w => by funext v; cases v <;> rfl
    have e2 : ∀ w : Wa ⊕ Wb → ℚ, Sum.elim x w ∘ Sum.map id Sum.inr = Sum.elim x (w ∘ Sum.inr) :=
      fun w => by funext v; cases v <;> rfl
    simp only [holds, val_mul, val_rename, e1, e2, ha, hb]
    constructor
    · rintro (⟨wa, hwa⟩ | ⟨wb, hwb⟩)
      · refine ⟨Sum.elim wa (fun _ => 0), ?_⟩
        simp [Sum.elim_comp_inl, hwa]
      · refine ⟨Sum.elim (fun _ => 0) wb, ?_⟩
        simp [Sum.elim_comp_inr, hwb]
    · rintro ⟨w, hw⟩
      rcases mul_eq_zero.mp hw with h | h
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩

end OMA.S_mo_86861.Aux

open OMA.S_mo_86861 OMA.S_mo_86861.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
  refine ⟨?_, ?_⟩
  · intro n c hc
    obtain ⟨W, iW, p, hp⟩ := key c
    refine ⟨W, iW, p, fun t => ?_⟩
    rw [hc t, not_not]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨w, hw⟩ := (hp _).mp hu
      exact ⟨u, w, hw⟩
    · rintro ⟨u, w, hw⟩
      exact ⟨u, (hp _).mpr ⟨w, hw⟩⟩
  · intro n m c hc
    obtain ⟨W, iW, p, hp⟩ := key c
    refine ⟨W, iW, p, fun t => ?_⟩
    rw [hc t]
    constructor
    · intro h u
      obtain ⟨v, hv⟩ := h u
      obtain ⟨w, hw⟩ := (hp _).mp hv
      exact ⟨v, w, hw⟩
    · intro h u
      obtain ⟨v, w, hw⟩ := h u
      exact ⟨v, (hp _).mpr ⟨w, hw⟩⟩
