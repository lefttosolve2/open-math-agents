import OMAStatements.S_mo_419963

namespace OMA.X_mo_419963
open TrivSqZeroExt OMA.S_mo_419963
variable {k : Type*} [Field k]

lemma left_mul (a : A k) (w : k × k) : a * inr w = inr (a.fst • w) := by
  ext <;> simp [TrivSqZeroExt.snd_mul]

lemma atom (w : k × k) (hw : w ≠ 0) : IsAtom (Ideal.span {(inr w : A k)}) := by
  rw [isAtom_iff_le_of_ge]
  constructor
  · intro h
    have hh := Ideal.mem_span_singleton_self (inr w : A k)
    rw [h, Ideal.mem_bot] at hh
    exact hw (inr_injective (show inr w = (inr (0 : k × k) : A k) by simpa using hh))
  · intro J hJ hle
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (hle hx)
    rw [left_mul] at ha
    have ha0 : a.fst ≠ 0 := by
      intro hz
      simp [hz] at ha
      exact hx0 ha.symm
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have h := J.mul_mem_left (inl a.fst⁻¹) hx
    rwa [← ha, left_mul, fst_inl, smul_smul, inv_mul_cancel₀ ha0, one_smul] at h

end OMA.X_mo_419963

open OMA.S_mo_419963 OMA.X_mo_419963 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have hu := Ideal.mem_span_singleton_self (u k)
  have hv := Ideal.mem_span_singleton_self (v k)
  refine ⟨atom _ (by simp), atom _ (by simp), ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp hy
    rw [u, left_mul] at ha
    rw [v, left_mul] at hb
    have eq := congrArg (fun z : A k => z.snd.1) (ha.trans hb.symm)
    simp at eq
    simpa [← ha, eq]
  · rintro ⟨e,he,him⟩
    have hv' : v k * e ∈ U k := by
      rw [← SetLike.mem_coe, ← him]
      exact ⟨v k, (le_sup_right : V k ≤ U k ⊔ V k) hv, rfl⟩
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hv'
    rw [u, left_mul, mul_comm (v k) e, v, left_mul] at ha
    have eq := congrArg (fun z : A k => z.snd.2) ha
    have he0 : e.fst = 0 := by simpa using eq.symm
    have hz : e = 0 := by
      rw [← he.eq]
      ext <;> simp [fst_mul, snd_mul, he0]
    have hmem : u k ∈ (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
      rw [him]; exact hu
    obtain ⟨b,_,hb⟩ := hmem
    have := congrArg (fun z : A k => z.snd.1) hb
    simpa [hz, u] using this
