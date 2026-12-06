import OMAStatements.S_mo_388726
import Mathlib

/-!
# Proof of mo-388726: Rice's theorem

Proves that any `ComputablePred` on `Nat.Partrec.Code` factoring through `c.eval ∈ C`
assigns the same truth value to all partial computable functions `f, g : ℕ →. ℕ`, by
constructing a self-referential diagonal code `c₀.curry e` using `Nat.Partrec.Code.curry`
and `Denumerable.ofNat_encode`.
-/

namespace OMA.P_mo_388726

private lemma rice_core (C : Set (ℕ →. ℕ))
    (D : Nat.Partrec.Code → Bool)
    (hD_comp : Computable D)
    (hD_iff : ∀ c : Nat.Partrec.Code, D c = true ↔ c.eval ∈ C)
    (h : ℕ →. ℕ) (hh : Nat.Partrec h)
    (hnone_notin : (fun _ : ℕ => (Part.none : Part ℕ)) ∉ C)
    (hh_in : h ∈ C) : False := by
  have hnone_part : Partrec (fun _ : ℕ × ℕ => (Part.none : Part ℕ)) :=
    (Partrec.nat_iff.mpr Nat.Partrec.none).comp Computable.fst
  have hh_part : Partrec (fun q : ℕ × ℕ => h q.2) :=
    (Partrec.nat_iff.mpr hh).comp Computable.snd
  have hcode : Computable (fun q : ℕ × ℕ =>
      (Denumerable.ofNat Nat.Partrec.Code q.1).curry q.1) := by
    have hp : Primrec (fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n).curry n) :=
      Nat.Partrec.Code.primrec₂_curry.comp (Primrec.ofNat Nat.Partrec.Code) Primrec.id
    exact hp.to_comp.comp Computable.fst
  have hcond : Computable (fun q : ℕ × ℕ =>
      D ((Denumerable.ofNat Nat.Partrec.Code q.1).curry q.1)) :=
    hD_comp.comp hcode
  let prog : ℕ × ℕ →. ℕ := fun q =>
    cond (D ((Denumerable.ofNat Nat.Partrec.Code q.1).curry q.1)) Part.none (h q.2)
  have hprog_part : Partrec prog := Partrec.cond hcond hnone_part hh_part
  have hprog_nat : Nat.Partrec (fun n => prog (Nat.unpair n)) :=
    Partrec.nat_iff.mp (hprog_part.comp Primrec.unpair.to_comp)
  obtain ⟨c0, hc0⟩ := Nat.Partrec.Code.exists_code.mp hprog_nat
  let e : ℕ := Encodable.encode c0
  let d : Nat.Partrec.Code := c0.curry e
  have hd_eval : ∀ x : ℕ, d.eval x =
      cond (D d) Part.none (h x) := by
    intro x
    have hcur : d.eval x = c0.eval (Nat.pair e x) := by
      simp [d, Nat.Partrec.Code.curry, Nat.Partrec.Code.eval]
      change (pure (Nat.pair e) <*> pure x) >>= c0.eval = c0.eval (Nat.pair e x)
      rw [pure_seq, map_pure]
      exact pure_bind (Nat.pair e x) (c0.eval : ℕ → Part ℕ)
    rw [hcur, hc0]
    dsimp only
    rw [Nat.unpair_pair]
    simp [prog, e, d, Denumerable.ofNat_encode]
  by_cases hdC : d.eval ∈ C
  · have hDt : D d = true := (hD_iff d).mpr hdC
    have heq : d.eval = fun _ => Part.none := by
      funext x
      rw [hd_eval x, hDt]
      rfl
    rw [heq] at hdC
    exact hnone_notin hdC
  · have hDf : D d = false := Bool.eq_false_iff.mpr (mt (hD_iff d).mp hdC)
    have heq : d.eval = h := by
      funext x
      rw [hd_eval x, hDf]
      rfl
    rw [← heq] at hh_in
    exact hdC hh_in

theorem main_proof : ∀ (C : Set (ℕ →. ℕ)), ComputablePred (fun c : Nat.Partrec.Code => c.eval ∈ C) →
    ∀ f g : ℕ →. ℕ, Nat.Partrec f → Nat.Partrec g → f ∈ C → g ∈ C := by
  intro C hC f g hf hg hfC
  obtain ⟨D, hD⟩ := hC
  let dec : Nat.Partrec.Code → Bool := fun c => @decide (c.eval ∈ C) (D c)
  have hdec_comp : Computable dec := hD
  have hdec_iff : ∀ c, dec c = true ↔ c.eval ∈ C := fun c => by
    dsimp [dec]
    exact decide_eq_true_iff
  by_cases hnone : (fun _ : ℕ => (Part.none : Part ℕ)) ∈ C
  · by_contra hgC
    let neg : Nat.Partrec.Code → Bool := fun c => !(dec c)
    have hneg_comp : Computable neg := (Primrec.not.to_comp).comp hdec_comp
    have hneg_iff : ∀ c, neg c = true ↔ c.eval ∈ Cᶜ := fun c => by
      dsimp [neg]
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.trans (not_congr (hdec_iff c))
    exact rice_core Cᶜ neg hneg_comp hneg_iff g hg (fun h => h hnone) hgC
  · exact False.elim (rice_core C dec hdec_comp hdec_iff f hf hnone hfC)

end OMA.P_mo_388726

theorem OMA.solution : type_of% @OMA.S_mo_388726.main := OMA.P_mo_388726.main_proof
