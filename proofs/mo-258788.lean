import OMAStatements.S_mo_258788

open OMA.S_mo_258788 Nat.Partrec.Code Encodable Denumerable
open Computable (fst snd)

theorem OMA.solution : type_of% @OMA.S_mo_258788.main := by
  intro g hg
  let F (e : ℕ) := Phi g (eval (ofNat Nat.Partrec.Code e))
  -- A single program takes the pair (index, input). Partial search preserves divergence.
  have hF : Partrec₂ F := by
    have ev : Partrec fun a : (ℕ × ℕ) × ℕ =>
        eval (ofNat Nat.Partrec.Code a.1.1) (Nat.pair a.1.2 a.2) :=
      eval_part.comp ((Computable.ofNat _).comp (fst.comp fst))
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
    have test : Partrec₂ fun a : ℕ × ℕ => fun y =>
        (eval (ofNat Nat.Partrec.Code a.1) (Nat.pair a.2 y)).map (fun m => decide (m = 0)) :=
      ev.map (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0)).to_comp.to₂
    exact (Partrec.rfind test).map (hg.comp snd).to₂
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec₂.unpaired'.mpr hF)
  -- Specialize only the index, leaving the input free.
  refine ⟨fun e => encode (curry c e), Computable.encode.comp
    (primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, ?_⟩
  intro e
  funext x
  rw [ofNat_encode, eval_curry, hc]
  simp [Nat.unpaired, F]
