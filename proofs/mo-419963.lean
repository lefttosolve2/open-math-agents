import OMAStatements.S_mo_419963
import Mathlib

namespace OMA.P419963

open TrivSqZeroExt OMA.S_mo_419963

variable (k : Type*) [Field k]

theorem mem_U (x : A k) : x ∈ U k ↔ x.fst = 0 ∧ x.snd.2 = 0 := by
  unfold U
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp [u]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.1, ?_⟩
    ext
    · simp [u, h1]
    · simp [u, h2]
    · simp [u, h2]

theorem mem_V (x : A k) : x ∈ V k ↔ x.fst = 0 ∧ x.snd.1 = 0 := by
  unfold V
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp [v]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.2, ?_⟩
    ext
    · simp [v, h1]
    · simp [v, h2]
    · simp [v, h2]

theorem u_ne : u k ≠ 0 := by
  intro h
  have := congrArg (fun x : A k => x.snd.1) h
  simp [u] at this

theorem v_ne : v k ≠ 0 := by
  intro h
  have := congrArg (fun x : A k => x.snd.2) h
  simp [v] at this

theorem atomU : IsAtom (U k) := by
  refine ⟨fun h => u_ne k ?_, fun I hI => ?_⟩
  · have : u k ∈ U k := Ideal.subset_span rfl
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hxU := (mem_U k x).1 (hI.le hx)
    have hc : x.snd.1 ≠ 0 := by
      intro hc
      apply hx0
      ext
      · exact hxU.1
      · exact hc
      · exact hxU.2
    apply hI.not_ge
    intro y hy
    have hyU := (mem_U k y).1 hy
    have : y = inl (y.snd.1 * (x.snd.1)⁻¹) * x := by
      ext
      · simp [hxU.1, hyU.1]
      · simp [hc]
      · simp [hxU.2, hyU.2]
    rw [this]
    exact I.mul_mem_left _ hx

theorem atomV : IsAtom (V k) := by
  refine ⟨fun h => v_ne k ?_, fun I hI => ?_⟩
  · have : v k ∈ V k := Ideal.subset_span rfl
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hxV := (mem_V k x).1 (hI.le hx)
    have hc : x.snd.2 ≠ 0 := by
      intro hc
      apply hx0
      ext
      · exact hxV.1
      · exact hxV.2
      · exact hc
    apply hI.not_ge
    intro y hy
    have hyV := (mem_V k y).1 hy
    have : y = inl (y.snd.2 * (x.snd.2)⁻¹) * x := by
      ext
      · simp [hxV.1, hyV.1]
      · simp [hxV.2, hyV.2]
      · simp [hc]
    rw [this]
    exact I.mul_mem_left _ hx

theorem disj : Disjoint (U k) (V k) := by
  rw [Submodule.disjoint_def]
  intro x hU hV
  have h1 := (mem_U k x).1 hU
  have h2 := (mem_V k x).1 hV
  ext
  · exact h1.1
  · exact h2.2
  · exact h1.2

theorem noIdem : ¬ ∃ e : A k, IsIdempotentElem e ∧
      (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) =
        (U k : Set (A k)) := by
  rintro ⟨e, he, himg⟩
  have hfst : e.fst * e.fst = e.fst := by
    have := congrArg TrivSqZeroExt.fst he
    simpa using this
  have hsnd : e.fst • e.snd + e.fst • e.snd = e.snd := by
    have := congrArg TrivSqZeroExt.snd he
    simpa [two_smul] using this
  have hq : e.fst * (e.fst - 1) = 0 := by linear_combination hfst
  rcases mul_eq_zero.1 hq with h0 | h1'
  · -- e = 0
    have hs : e.snd = 0 := by
      rw [h0, zero_smul, add_zero] at hsnd
      exact hsnd.symm
    have hu : u k ∈ (U k : Set (A k)) := Ideal.subset_span rfl
    rw [← himg] at hu
    obtain ⟨x, _, hx⟩ := hu
    apply u_ne k
    rw [← hx]
    have : e = 0 := by ext <;> simp [h0, hs]
    rw [this]
    exact mul_zero x
  · have h1 : e.fst = 1 := sub_eq_zero.1 h1'
    have hs : e.snd = 0 := by
      rw [h1, one_smul] at hsnd
      have := congrArg (fun z => z - e.snd) hsnd
      simpa using this
    have he1 : e = 1 := by ext <;> simp [h1, hs]
    have hv : v k ∈ ((U k ⊔ V k : Ideal (A k)) : Set (A k)) :=
      (le_sup_right : V k ≤ U k ⊔ V k) (Ideal.subset_span rfl)
    have hvU : v k ∈ (U k : Set (A k)) := by
      rw [← himg]
      exact ⟨v k, hv, by rw [he1]; exact mul_one (v k)⟩
    have := (mem_U k (v k)).1 hvU
    simp [v] at this

end OMA.P419963

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := fun k _ =>
  ⟨OMA.P419963.atomU k, OMA.P419963.atomV k, OMA.P419963.disj k, OMA.P419963.noIdem k⟩
