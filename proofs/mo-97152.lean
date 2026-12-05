import OMAStatements.S_mo_97152
open OMA.S_mo_97152
open Nat.Partrec (Code)
namespace OMAAux_S_mo_97152
open Nat.Partrec (Code)
def step (e : Nat.Partrec.Code) (s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun s acc => if acc = 0 then (if (Nat.Partrec.Code.evaln (s+1) e 0).isSome then s + 1 else 0) else acc) s
def out (e : Nat.Partrec.Code) (s : ℕ) : ℕ :=
  if step e s = 0 then Nat.pair (Encodable.encode (0:ℤ)) 0
  else Nat.pair (Encodable.encode (1:ℤ)) (step e s)
theorem main_aux : ¬ ∃ tester : Code, ∀ c : Code, ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc 0 1) → Represents c f →
    (1 ∈ tester.eval (Encodable.encode c) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) ∨
    (0 ∈ tester.eval (Encodable.encode c) ∧
      ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x)  := by
  rintro ⟨tester, ht⟩
  have hstep0 : ∀ e : Nat.Partrec.Code, step e 0 = 0 := fun e => rfl
  have hstepS : ∀ (e : Nat.Partrec.Code) (s : ℕ), step e (s+1) = if step e s = 0 then
      (if (Nat.Partrec.Code.evaln (s+1) e 0).isSome then s + 1 else 0) else step e s := fun e s => rfl
  have hstepP : Primrec₂ step := by
    have hg : Primrec₂ (fun (e : Code) (q : ℕ × ℕ) =>
        if q.2 = 0 then (if (Code.evaln (q.1+1) e 0).isSome then q.1 + 1 else 0) else q.2) := by
      have hev : Primrec (fun a : Code × (ℕ × ℕ) => Code.evaln (a.2.1+1) a.1 0) := by
        have := Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
            (Primrec.const 0) : Primrec (fun a : Code × (ℕ × ℕ) => ((a.2.1+1, a.1), 0)))
        exact this
      refine Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) ?_
        (Primrec.snd.comp Primrec.snd)
      refine Primrec.ite ?_ (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
      exact Primrec.eq.comp (Primrec.option_isSome.comp hev) (Primrec.const true)
    exact Primrec.nat_rec (f := fun _ : Code => 0) (Primrec.const 0) hg
  have houtP : Primrec₂ out := by
    refine Primrec.ite (Primrec.eq.comp hstepP (Primrec.const 0)) (Primrec.const _) ?_
    exact Primrec₂.natPair.comp (Primrec.const _) hstepP
  have haux : Computable₂ (fun (e : Code) (n : ℕ) => out e (n.unpair.2 + 1)) :=
    (houtP.comp Primrec.fst (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
  obtain ⟨c0, hc0⟩ : ∃ c0 : Code, ∀ e : Code, ∀ n : ℕ,
      c0.eval (Nat.pair (Encodable.encode e) n) = Part.some (out e (n.unpair.2 + 1)) := by
    have hp : Nat.Partrec (fun m => Part.some (out (Denumerable.ofNat Code m.unpair.1) (m.unpair.2.unpair.2 + 1))) := by
      apply Partrec.nat_iff.mp
      exact (haux.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
        (Computable.snd.comp Computable.unpair)).partrec
    obtain ⟨c0, h⟩ := Code.exists_code.mp hp
    refine ⟨c0, fun e n => ?_⟩
    rw [h]
    simp
  let c : Code → Code := fun e => Code.curry c0 (Encodable.encode e)
  have hc : ∀ e n, (c e).eval n = Part.some (out e (n.unpair.2 + 1)) := by
    intro e n
    simp only [c, Code.eval_curry]
    exact hc0 e n
  have mono : ∀ (e : Code) (s t : ℕ), step e s ≠ 0 → s ≤ t → step e t = step e s := by
    intro e s t h hst
    induction hst with
    | refl => rfl
    | step _ ih => rw [hstepS, if_neg (ih ▸ h), ih]
  have hsome : ∀ (e : Code) (s : ℕ), step e s ≠ 0 → (Code.evaln (step e s) e 0).isSome ∧ step e s ≤ s := by
    intro e s
    induction s with
    | zero => intro h; exact absurd (hstep0 e) h
    | succ s ih =>
      intro h
      rw [hstepS] at h ⊢
      by_cases h0 : step e s = 0
      · rw [if_pos h0] at h ⊢
        by_cases h1 : (Code.evaln (s+1) e 0).isSome
        · rw [if_pos h1]; exact ⟨h1, le_rfl⟩
        · rw [if_neg h1] at h; exact absurd rfl h
      · rw [if_neg h0]
        exact ⟨(ih h0).1, Nat.le_succ_of_le (ih h0).2⟩
  have hfound : ∀ (e : Code) (s : ℕ), (Code.evaln (s+1) e 0).isSome → step e (s+1) ≠ 0 := by
    intro e s h
    rw [hstepS]
    by_cases h0 : step e s = 0
    · rw [if_pos h0, if_pos h]; exact Nat.succ_ne_zero _
    · rw [if_neg h0]; exact h0
  have halts : ∀ e : Code, (e.eval 0).Dom ↔ ∃ s, step e s ≠ 0 := by
    intro e
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp (Part.get_mem h)
      refine ⟨k + 1, hfound e k ?_⟩
      have := Code.evaln_mono (Nat.le_succ k) hk
      exact Option.isSome_iff_exists.mpr ⟨_, this⟩
    · rintro ⟨s, hs⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hsome e s hs).1
      exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩
  have hval : ∀ (a : ℤ) (b : ℕ), rationalValue (Nat.pair (Encodable.encode a) b) = (a : ℝ) / (b + 1) := by
    intro a b
    unfold rationalValue
    rw [Nat.unpair_pair]
    show ((Denumerable.ofNat ℤ (Encodable.encode a) : ℤ) : ℝ) / (b + 1) = _
    rw [Denumerable.ofNat_encode]
  have hrep : ∀ e : Code, ∃ g : ℝ, (0 < g ↔ (e.eval 0).Dom) ∧ Represents (c e) (fun _ => g) := by
    intro e
    by_cases h : ∃ s, step e s ≠ 0
    · obtain ⟨s0, hs0⟩ := h
      set t := step e s0 with ht0
      refine ⟨1 / ((t:ℝ) + 1), ⟨fun _ => (halts e).mpr ⟨s0, hs0⟩, fun _ => by positivity⟩, ?_⟩
      intro x k _
      refine ⟨out e (k+1), ?_, ?_⟩
      · rw [hc]; simp
      · by_cases hk : step e (k+1) = 0
        · have hlt : k + 1 < s0 := by
            by_contra hcon
            push Not at hcon
            exact hs0 (ht0 ▸ (by rw [← mono e s0 (k+1) hs0 hcon]; exact hk))
          have htk : k + 1 < t := by
            by_contra hcon
            push Not at hcon
            obtain ⟨m, hm⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
            have h1 := (hsome e s0 hs0).1
            rw [← ht0, hm] at h1
            have h2 := hfound e m h1
            rw [← hm] at h2
            exact h2 (by
              by_contra h3
              exact h3 (by
                have := mono e t (k+1) h2 hcon
                exact absurd (this ▸ hk) h2))
          simp only [out, if_pos hk]
          rw [hval]
          simp only [Int.cast_zero, zero_div, zero_sub, abs_neg]
          rw [abs_of_nonneg (by positivity)]
          apply one_div_le_one_div_of_le (by positivity)
          have : (k:ℝ) ≤ t := by exact_mod_cast (by omega : k ≤ t)
          linarith
        · have e1 : step e (k+1) = t := by
            rcases le_total (k+1) s0 with h1 | h1
            · exact (mono e (k+1) s0 hk h1).symm
            · exact mono e s0 (k+1) hs0 h1
          simp only [out, if_neg hk]
          rw [hval, e1]
          simp only [Int.cast_one, sub_self, abs_zero]
          positivity
    · push Not at h
      refine ⟨0, ⟨fun h0 => absurd h0 (lt_irrefl _), fun hd => ?_⟩, ?_⟩
      · obtain ⟨s, hs⟩ := (halts e).mp hd
        exact absurd (h s) hs
      · intro x k _
        refine ⟨out e (k+1), ?_, ?_⟩
        · rw [hc]; simp
        · simp only [out, if_pos (h (k+1))]
          rw [hval]
          simp only [Int.cast_zero, zero_div, sub_self, abs_zero]
          positivity
  have dec : ∀ e : Code, (1 ∈ tester.eval (Encodable.encode (c e)) ∧ (e.eval 0).Dom) ∨
      (0 ∈ tester.eval (Encodable.encode (c e)) ∧ ¬ (e.eval 0).Dom) := by
    intro e
    obtain ⟨g, hg, hr⟩ := hrep e
    have hpos : (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => g) x) ↔ (e.eval 0).Dom := by
      rw [← hg]
      exact ⟨fun h => h 0 ⟨le_rfl, zero_le_one⟩, fun h _ _ => h⟩
    have := ht (c e) (fun _ => g) continuousOn_const hr
    rwa [hpos] at this
  have hcP : Computable c :=
    (Code.primrec₂_curry.comp (Primrec.const c0) Primrec.encode).to_comp
  have hT : Partrec (fun e : Code => tester.eval (Encodable.encode (c e))) :=
    (Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨tester, rfl⟩)).comp (Computable.encode.comp hcP)
  have hdom : ∀ e : Code, (tester.eval (Encodable.encode (c e))).Dom := by
    intro e
    rcases dec e with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Part.dom_iff_mem.mpr ⟨_, h⟩
  have hTc : Computable (fun e : Code => (tester.eval (Encodable.encode (c e))).get (hdom e)) :=
    hT.of_eq_tot (fun e => Part.get_mem (hdom e))
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun e =>
    decide ((tester.eval (Encodable.encode (c e))).get (hdom e) = 1), ?_, ?_⟩
  · have : Primrec (fun m : ℕ => decide (m = 1)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
    exact this.to_comp.comp hTc
  · funext e
    apply propext
    rcases dec e with ⟨h, hd⟩ | ⟨h, hd⟩
    · have := Part.get_eq_of_mem h (hdom e)
      simp only [this, decide_true, hd]
    · have := Part.get_eq_of_mem h (hdom e)
      simp only [this, hd, false_iff]
      decide
end OMAAux_S_mo_97152

theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by exact @OMAAux_S_mo_97152.main_aux
