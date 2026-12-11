import OMAStatements.S_mo_70461

open OMA.S_mo_70461

theorem OMA.solution : type_of% @OMA.S_mo_70461.main := by
  intro F₁ F₂ _ equiv₁ _ subst bind eqNum evalGraph hcongr hsubst htrans
    hgraph hcomp hrec φ
  let f : Nat.Partrec.Code → Nat.Partrec.Code := fun c =>
    Nat.Partrec.Code.const (Encodable.encode (bind (evalGraph (Encodable.encode c)) φ))
  have h₁ : Computable (fun c : Nat.Partrec.Code =>
      bind (evalGraph (Encodable.encode c)) φ) := by
    exact (hcomp φ).comp Computable.encode
  have h₂ : Computable (fun c : Nat.Partrec.Code =>
      Encodable.encode (bind (evalGraph (Encodable.encode c)) φ)) := by
    exact Computable.encode.comp h₁
  have hconst : Computable Nat.Partrec.Code.const := by
    exact Primrec.to_comp Nat.Partrec.Code.primrec_const
  have hf : Computable f := hconst.comp h₂
  obtain ⟨c, hc⟩ := hrec f hf
  let θ : F₁ := bind (evalGraph (Encodable.encode c)) φ
  have hcθ : Encodable.encode θ ∈ c.eval 0 := by
    rw [← hc]
    simp [f, θ]
  refine ⟨θ, htrans θ (bind (eqNum (Encodable.encode θ)) φ)
    (subst φ (Encodable.encode θ)) ?_ (hsubst φ (Encodable.encode θ))⟩
  exact hcongr _ _ _ (hgraph c (Encodable.encode θ) hcθ)
