import OMAStatements.S_mo_508591

namespace OMA.S_mo_508591_Proof

open Nat.Partrec (Code)
open Nat.Partrec.Code
open OMA.S_mo_508591

theorem evalZero_encode (c : Code) : evalZero (Encodable.encode c) = c.eval 0 := by
  unfold evalZero
  rw [Denumerable.ofNat_encode]

theorem evalZero_partrec : Partrec evalZero := by
  unfold evalZero
  exact eval_part.comp (Computable.ofNat Code) (Computable.const 0)

theorem key (h : ℕ → Part ℕ) (hh : Partrec h)
    (hext : ∀ e v, v ∈ evalZero e → v ∈ h e) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ e, h (s e) = evalZero e := by
  have hf : Partrec (fun a : Code × ℕ => evalZero a.2) :=
    evalZero_partrec.comp Computable.snd
  have hcur : Computable (fun a : Code × ℕ => Encodable.encode (curry a.1 a.2)) :=
    Computable.encode.comp (primrec₂_curry.to_comp.comp Computable.fst Computable.snd)
  have hg : Partrec (fun a : Code × ℕ => (h (Encodable.encode (curry a.1 a.2))).map (· + 1)) :=
    Partrec.map (hh.comp hcur) (Computable.succ.comp Computable.snd).to₂
  obtain ⟨k, hk, K⟩ := Partrec.merge' hf hg
  have hF : Partrec₂ (fun (c : Code) (n : ℕ) => k (c, (Nat.unpair n).1)) :=
    hk.comp (Computable.pair Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
  obtain ⟨c, hc⟩ := fixed_point₂ hF
  refine ⟨fun e => Encodable.encode (curry c e), ?_, ?_⟩
  · exact Computable.encode.comp (primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  intro e
  have hz : evalZero (Encodable.encode (curry c e)) = k (c, e) := by
    rw [evalZero_encode, eval_curry, hc]
    simp
  have A : ∀ y ∈ k (c, e), y ∈ evalZero e := by
    intro y hy
    rcases (K (c, e)).1 y hy with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨v, hv, rfl⟩ := Part.mem_map_iff _ |>.1 h1
      have : v + 1 ∈ h (Encodable.encode (curry c e)) := hext _ _ (by rw [hz]; exact hy)
      have := Part.mem_unique hv this
      omega
  have T : ∀ y ∈ k (c, e), y ∈ h (Encodable.encode (curry c e)) :=
    fun y hy => hext _ _ (by rw [hz]; exact hy)
  apply Part.ext
  intro v
  constructor
  · intro hv
    have hd : (k (c, e)).Dom := (K (c, e)).2.2 (Or.inr (by simpa using Part.dom_iff_mem.2 ⟨v, hv⟩))
    have hy : (k (c, e)).get hd ∈ k (c, e) := Part.get_mem hd
    have := Part.mem_unique hv (T _ hy)
    rw [this]
    exact A _ hy
  · intro hv
    have hd : (k (c, e)).Dom := (K (c, e)).2.2 (Or.inl (Part.dom_iff_mem.2 ⟨v, hv⟩))
    have hy : (k (c, e)).get hd ∈ k (c, e) := Part.get_mem hd
    have := Part.mem_unique hv (A _ hy)
    rw [this]
    exact T _ hy

end OMA.S_mo_508591_Proof

theorem OMA.solution : type_of% @OMA.S_mo_508591.main :=
  fun h hh hext => OMA.S_mo_508591_Proof.key h hh hext
