import OMAStatements.S_mo_256795
import Mathlib

-- Argument: Aczel-slash / Friedman-style gluing proof of Harrop's rule for IPC,
-- relative to the context [¬A]. Source question: https://mathoverflow.net/questions/256795
-- (the closed-term/normalization idea of Christopher King's answer, done semantically).

namespace MO256795
open OMA.S_mo_256795

theorem sub_cons {Γ Δ : List Form} (φ : Form) (hs : ∀ x ∈ Γ, x ∈ Δ) :
    ∀ x ∈ φ :: Γ, x ∈ φ :: Δ := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons.mpr (Or.inr (hs x h))

theorem weaken {Γ : List Form} {φ : Form} (h : Deriv Γ φ) :
    ∀ Δ : List Form, (∀ x ∈ Γ, x ∈ Δ) → Deriv Δ φ := by
  induction h with
  | ax hm => intro Δ hs; exact Deriv.ax (hs _ hm)
  | botE _ ih => intro Δ hs; exact Deriv.botE (ih Δ hs)
  | andI _ _ ih1 ih2 => intro Δ hs; exact Deriv.andI (ih1 Δ hs) (ih2 Δ hs)
  | andE1 _ ih => intro Δ hs; exact Deriv.andE1 (ih Δ hs)
  | andE2 _ ih => intro Δ hs; exact Deriv.andE2 (ih Δ hs)
  | orI1 _ ih => intro Δ hs; exact Deriv.orI1 (ih Δ hs)
  | orI2 _ ih => intro Δ hs; exact Deriv.orI2 (ih Δ hs)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hs
    exact Deriv.orE (ih1 Δ hs) (ih2 _ (sub_cons _ hs)) (ih3 _ (sub_cons _ hs))
  | impI _ ih => intro Δ hs; exact Deriv.impI (ih _ (sub_cons _ hs))
  | impE _ _ ih1 ih2 => intro Δ hs; exact Deriv.impE (ih1 Δ hs) (ih2 Δ hs)

theorem closeCtx (Δ : List Form) (Γ : List Form) :
    ∀ φ, Deriv Γ φ → (∀ ψ ∈ Γ, Deriv Δ ψ) → Deriv Δ φ := by
  induction Γ with
  | nil =>
    intro φ h _
    exact weaken h Δ (by intro x hx; simp at hx)
  | cons ψ Γ' ih =>
    intro φ h hall
    have hψ : Deriv Δ ψ := hall ψ (List.mem_cons.mpr (Or.inl rfl))
    exact Deriv.impE
      (ih _ (Deriv.impI h) (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx)))) hψ

def Sl (Δ : List Form) : Form → Prop
  | .var n => Deriv Δ (.var n)
  | .bot => Deriv Δ .bot
  | .and a b => Sl Δ a ∧ Sl Δ b
  | .or a b => Deriv Δ (.or a b) ∧ (Sl Δ a ∨ Sl Δ b)
  | .imp a b => Deriv Δ (.imp a b) ∧ (Sl Δ a → Sl Δ b)

theorem sl_var (Δ : List Form) (n : ℕ) : Sl Δ (.var n) ↔ Deriv Δ (.var n) := Iff.rfl
theorem sl_bot (Δ : List Form) : Sl Δ .bot ↔ Deriv Δ .bot := Iff.rfl
theorem sl_and (Δ : List Form) (a b : Form) : Sl Δ (.and a b) ↔ Sl Δ a ∧ Sl Δ b := Iff.rfl
theorem sl_or (Δ : List Form) (a b : Form) :
    Sl Δ (.or a b) ↔ Deriv Δ (.or a b) ∧ (Sl Δ a ∨ Sl Δ b) := Iff.rfl
theorem sl_imp (Δ : List Form) (a b : Form) :
    Sl Δ (.imp a b) ↔ Deriv Δ (.imp a b) ∧ (Sl Δ a → Sl Δ b) := Iff.rfl

theorem sl_deriv (Δ : List Form) : ∀ φ, Sl Δ φ → Deriv Δ φ := by
  intro φ
  induction φ with
  | var n => intro h; exact (sl_var Δ n).mp h
  | bot => intro h; exact (sl_bot Δ).mp h
  | and a b iha ihb =>
    intro h
    have h' := (sl_and Δ a b).mp h
    exact Deriv.andI (iha h'.1) (ihb h'.2)
  | or a b _ _ => intro h; exact ((sl_or Δ a b).mp h).1
  | imp a b _ _ => intro h; exact ((sl_imp Δ a b).mp h).1

theorem ex_falso (Δ : List Form) : ∀ φ, Deriv Δ .bot → Sl Δ φ := by
  intro φ
  induction φ with
  | var n => intro h; exact (sl_var Δ n).mpr (Deriv.botE h)
  | bot => intro h; exact (sl_bot Δ).mpr h
  | and a b iha ihb => intro h; exact (sl_and Δ a b).mpr ⟨iha h, ihb h⟩
  | or a b iha ihb =>
    intro h; exact (sl_or Δ a b).mpr ⟨Deriv.botE h, Or.inl (iha h)⟩
  | imp a b iha ihb =>
    intro h; exact (sl_imp Δ a b).mpr ⟨Deriv.botE h, fun _ => ihb h⟩

theorem cons_sl (Δ : List Form) {φ : Form} {Γ : List Form} (s : Sl Δ φ)
    (hΓ : ∀ ψ ∈ Γ, Sl Δ ψ) : ∀ x ∈ φ :: Γ, Sl Δ x := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]; exact s
  · exact hΓ x h

theorem slash (Δ : List Form) {Γ : List Form} {φ : Form} (h : Deriv Γ φ) :
    (∀ ψ ∈ Γ, Sl Δ ψ) → Sl Δ φ := by
  have hd : ∀ {Γ : List Form} {φ : Form}, Deriv Γ φ → (∀ ψ ∈ Γ, Sl Δ ψ) → Deriv Δ φ :=
    fun {Γ φ} h hΓ => closeCtx Δ Γ φ h (fun ψ hψ => sl_deriv Δ ψ (hΓ ψ hψ))
  induction h with
  | ax hm => intro hΓ; exact hΓ _ hm
  | botE d ih => intro hΓ; exact ex_falso Δ _ ((sl_bot Δ).mp (ih hΓ))
  | andI d1 d2 ih1 ih2 => intro hΓ; exact (sl_and Δ _ _).mpr ⟨ih1 hΓ, ih2 hΓ⟩
  | andE1 d ih => intro hΓ; exact ((sl_and Δ _ _).mp (ih hΓ)).1
  | andE2 d ih => intro hΓ; exact ((sl_and Δ _ _).mp (ih hΓ)).2
  | orI1 d ih =>
    intro hΓ
    exact (sl_or Δ _ _).mpr ⟨hd (Deriv.orI1 d) hΓ, Or.inl (ih hΓ)⟩
  | orI2 d ih =>
    intro hΓ
    exact (sl_or Δ _ _).mpr ⟨hd (Deriv.orI2 d) hΓ, Or.inr (ih hΓ)⟩
  | orE d1 d2 d3 ih1 ih2 ih3 =>
    intro hΓ
    have h1 := (sl_or Δ _ _).mp (ih1 hΓ)
    rcases h1.2 with s | s
    · exact ih2 (cons_sl Δ s hΓ)
    · exact ih3 (cons_sl Δ s hΓ)
  | impI d ih =>
    intro hΓ
    exact (sl_imp Δ _ _).mpr ⟨hd (Deriv.impI d) hΓ, fun s => ih (cons_sl Δ s hΓ)⟩
  | impE d1 d2 ih1 ih2 =>
    intro hΓ
    exact ((sl_imp Δ _ _).mp (ih1 hΓ)).2 (ih2 hΓ)

end MO256795

open MO256795 OMA.S_mo_256795 in
theorem OMA.solution : type_of% @OMA.S_mo_256795.main := by
  intro A B C h
  have hneg : Deriv [Form.neg A] (Form.neg A) := Deriv.ax (by simp)
  have hBC : Deriv [Form.neg A] (Form.or B C) :=
    Deriv.impE (weaken h _ (by intro x hx; simp at hx)) hneg
  have hs : ∀ ψ ∈ [Form.neg A], Sl [Form.neg A] ψ := by
    intro ψ hψ
    have e : ψ = Form.neg A := by simpa using hψ
    subst e
    show Sl [Form.neg A] (Form.imp A Form.bot)
    refine (sl_imp _ _ _).mpr ⟨hneg, fun s => ?_⟩
    exact (sl_bot _).mpr (Deriv.impE hneg (sl_deriv _ _ s))
  have key := (sl_or _ _ _).mp (slash [Form.neg A] hBC hs)
  rcases key.2 with s | s
  · exact Deriv.orI1 (Deriv.impI (sl_deriv _ _ s))
  · exact Deriv.orI2 (Deriv.impI (sl_deriv _ _ s))
