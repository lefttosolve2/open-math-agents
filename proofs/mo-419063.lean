import OMAStatements.S_mo_419063

namespace OMA.P_mo_419063

open OMA.S_mo_419063 PowerSeries

/-! Following the comment by Joseph Van Name: `V'` is the space of sequences whose
generating function is a rational function `P/Q` with `Q(1) ≠ 0`, and `σ` evaluates the
rational function at `1`. -/

/-- `a` has generating function `P/Q` with `Q(1) ≠ 0`. -/
def Rep (a : ℕ → ℂ) (P Q : Polynomial ℂ) : Prop :=
  Q.eval 1 ≠ 0 ∧ mk a * (Q : PowerSeries ℂ) = (P : PowerSeries ℂ)

lemma mk_add (a b : ℕ → ℂ) : mk (a + b) = mk a + mk b := by
  ext n; simp

lemma mk_smul (c : ℂ) (a : ℕ → ℂ) : mk (c • a) = C c * mk a := by
  ext n; simp

lemma mk_conv (a b : ℕ → ℂ) : mk (conv a b) = mk a * mk b := by
  ext n; simp [conv, coeff_mul]

lemma rep_add {a b : ℕ → ℂ} {P1 Q1 P2 Q2 : Polynomial ℂ} (h1 : Rep a P1 Q1) (h2 : Rep b P2 Q2) :
    Rep (a + b) (P1 * Q2 + P2 * Q1) (Q1 * Q2) := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [mk_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
    ← h1.2, ← h2.2]
  ring

lemma rep_smul (c : ℂ) {a : ℕ → ℂ} {P Q : Polynomial ℂ} (h : Rep a P Q) :
    Rep (c • a) (Polynomial.C c * P) Q := by
  refine ⟨h.1, ?_⟩
  rw [mk_smul, Polynomial.coe_mul, Polynomial.coe_C, ← h.2]
  ring

lemma rep_conv {a b : ℕ → ℂ} {P1 Q1 P2 Q2 : Polynomial ℂ} (h1 : Rep a P1 Q1) (h2 : Rep b P2 Q2) :
    Rep (conv a b) (P1 * P2) (Q1 * Q2) := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [mk_conv, Polynomial.coe_mul, Polynomial.coe_mul, ← h1.2, ← h2.2]
  ring

lemma rep_zero : Rep 0 0 1 := ⟨by simp, by ext n; simp⟩

lemma rep_geom (z : ℂ) (hz : z ≠ 1) :
    Rep (fun n => z ^ n) 1 (1 - Polynomial.C z * Polynomial.X) := by
  refine ⟨by simp [sub_eq_zero, Ne.symm hz], ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_one]
  ext n
  rw [mul_sub, mul_one, map_sub]
  rcases n with _ | n
  · simp
  · rw [show mk (fun n => z ^ n) * (C z * X) = X * (C z * mk (fun n => z ^ n)) by ring,
      coeff_succ_X_mul]
    simp [pow_succ, mul_comm]

lemma rep_unique {a : ℕ → ℂ} {P1 Q1 P2 Q2 : Polynomial ℂ} (h1 : Rep a P1 Q1) (h2 : Rep a P2 Q2) :
    P1.eval 1 / Q1.eval 1 = P2.eval 1 / Q2.eval 1 := by
  have e : ((P1 * Q2 : Polynomial ℂ) : PowerSeries ℂ) = ((P2 * Q1 : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h1.2, ← h2.2]; ring
  have e' : P1 * Q2 = P2 * Q1 := Polynomial.coe_inj.1 e
  have := congrArg (Polynomial.eval 1) e'
  simp only [Polynomial.eval_mul] at this
  rw [div_eq_div_iff h1.1 h2.1]
  exact this

def Vp : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | ∃ P Q, Rep a P Q}
  add_mem' := by
    rintro a b ⟨P1, Q1, h1⟩ ⟨P2, Q2, h2⟩
    exact ⟨_, _, rep_add h1 h2⟩
  zero_mem' := ⟨0, 1, rep_zero⟩
  smul_mem' := by
    rintro c a ⟨P, Q, h⟩
    exact ⟨_, _, rep_smul c h⟩

lemma mem_Vp {a : ℕ → ℂ} : a ∈ Vp ↔ ∃ P Q, Rep a P Q := Iff.rfl

noncomputable def sval (a : Vp) : ℂ :=
  (Classical.choose a.2).eval 1 / (Classical.choose (Classical.choose_spec a.2)).eval 1

lemma sval_eq (a : Vp) {P Q : Polynomial ℂ} (h : Rep a P Q) : sval a = P.eval 1 / Q.eval 1 :=
  rep_unique (Classical.choose_spec (Classical.choose_spec a.2)) h

noncomputable def sigma : Vp →ₗ[ℂ] ℂ where
  toFun := sval
  map_add' := by
    intro a b
    obtain ⟨P1, Q1, h1⟩ := a.2
    obtain ⟨P2, Q2, h2⟩ := b.2
    rw [sval_eq (a + b) (rep_add h1 h2), sval_eq a h1, sval_eq b h2]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    field_simp [h1.1, h2.1]
  map_smul' := by
    intro c a
    obtain ⟨P, Q, h⟩ := a.2
    rw [sval_eq (c • a) (rep_smul c h), sval_eq a h]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, RingHom.id_apply, smul_eq_mul]
    ring

theorem solution_main : ∃ (V' : Submodule ℂ (ℕ → ℂ)) (σ : V' →ₗ[ℂ] ℂ),
    (∀ z : ℂ, z ≠ 1 → ∃ h : (fun n => z ^ n) ∈ V', σ ⟨fun n => z ^ n, h⟩ = 1 / (1 - z)) ∧
    (∀ a ∈ V', ∀ b ∈ V', conv a b ∈ V') ∧
    (∀ a b : V', ∀ h : conv (a : ℕ → ℂ) (b : ℕ → ℂ) ∈ V',
      σ ⟨conv (a : ℕ → ℂ) (b : ℕ → ℂ), h⟩ = σ a * σ b) := by
  refine ⟨Vp, sigma, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨mem_Vp.2 ⟨_, _, rep_geom z hz⟩, ?_⟩
    show sval _ = _
    rw [sval_eq _ (rep_geom z hz)]
    simp
  · intro a ha b hb
    obtain ⟨P1, Q1, h1⟩ := mem_Vp.1 ha
    obtain ⟨P2, Q2, h2⟩ := mem_Vp.1 hb
    exact mem_Vp.2 ⟨_, _, rep_conv h1 h2⟩
  · intro a b h
    obtain ⟨P1, Q1, h1⟩ := mem_Vp.1 a.2
    obtain ⟨P2, Q2, h2⟩ := mem_Vp.1 b.2
    show sval ⟨conv (a : ℕ → ℂ) (b : ℕ → ℂ), h⟩ = sval a * sval b
    rw [sval_eq ⟨conv (a : ℕ → ℂ) (b : ℕ → ℂ), h⟩ (rep_conv h1 h2), sval_eq a h1, sval_eq b h2]
    simp only [Polynomial.eval_mul]
    field_simp [h1.1, h2.1]

end OMA.P_mo_419063

theorem OMA.solution : type_of% @OMA.S_mo_419063.main := OMA.P_mo_419063.solution_main
