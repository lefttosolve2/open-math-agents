import OMAStatements.S_mo_419963
import Mathlib.Tactic

namespace OMA.Proof_mo_419963

open OMA.S_mo_419963
open TrivSqZeroExt

private lemma mem_U_iff {k : Type*} [Field k] {x : A k} :
    x ∈ U k ↔ x.fst = 0 ∧ x.snd.2 = 0 := by
  rw [U, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [u]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.1, ?_⟩
    ext <;> simp [u, h1, h2]

private lemma mem_V_iff {k : Type*} [Field k] {x : A k} :
    x ∈ V k ↔ x.fst = 0 ∧ x.snd.1 = 0 := by
  rw [V, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [v]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.2, ?_⟩
    ext <;> simp [v, h1, h2]

private lemma isAtom_U (k : Type*) [Field k] : IsAtom (U k) := by
  refine ⟨fun hbot => ?_, fun I hI => ?_⟩
  · have hu : u k ∈ (⊥ : Ideal (A k)) := hbot ▸ Ideal.subset_span rfl
    rw [Submodule.mem_bot] at hu
    have h1 : (u k).snd.1 = (0 : k) := congr_arg (fun z : A k => z.snd.1) hu
    simp [u] at h1
  · by_contra hne
    obtain ⟨x, hxI, hxne⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_bot_iff]
      exact hall
    have hxU : x ∈ U k := hI.le hxI
    rw [mem_U_iff] at hxU
    have hx1 : x.snd.1 ≠ 0 := by
      intro h0
      apply hxne
      ext <;> simp [hxU.1, hxU.2, h0]
    have huI : u k ∈ I := by
      have hmul : inl x.snd.1⁻¹ * x ∈ I := I.mul_mem_left (inl x.snd.1⁻¹) hxI
      have heq : inl x.snd.1⁻¹ * x = u k := by
        ext <;> simp [u, hxU.1, hxU.2, inv_mul_cancel₀ hx1]
      rwa [heq] at hmul
    have hUleI : U k ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huI)
    exact not_le_of_gt hI hUleI

private lemma isAtom_V (k : Type*) [Field k] : IsAtom (V k) := by
  refine ⟨fun hbot => ?_, fun I hI => ?_⟩
  · have hv : v k ∈ (⊥ : Ideal (A k)) := hbot ▸ Ideal.subset_span rfl
    rw [Submodule.mem_bot] at hv
    have h2 : (v k).snd.2 = (0 : k) := congr_arg (fun z : A k => z.snd.2) hv
    simp [v] at h2
  · by_contra hne
    obtain ⟨x, hxI, hxne⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_bot_iff]
      exact hall
    have hxV : x ∈ V k := hI.le hxI
    rw [mem_V_iff] at hxV
    have hx2 : x.snd.2 ≠ 0 := by
      intro h0
      apply hxne
      ext <;> simp [hxV.1, hxV.2, h0]
    have hvI : v k ∈ I := by
      have hmul : inl x.snd.2⁻¹ * x ∈ I := I.mul_mem_left (inl x.snd.2⁻¹) hxI
      have heq : inl x.snd.2⁻¹ * x = v k := by
        ext <;> simp [v, hxV.1, hxV.2, inv_mul_cancel₀ hx2]
      rwa [heq] at hmul
    have hVleI : V k ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hvI)
    exact not_le_of_gt hI hVleI

private lemma disjoint_U_V (k : Type*) [Field k] : Disjoint (U k) (V k) := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  have hxU : x ∈ U k := hx.1
  have hxV : x ∈ V k := hx.2
  rw [mem_U_iff] at hxU
  rw [mem_V_iff] at hxV
  rw [Submodule.mem_bot]
  ext <;> simp [hxU.1, hxU.2, hxV.2]

private lemma no_splitting_idempotent (k : Type*) [Field k] :
    ¬ ∃ e : A k, IsIdempotentElem e ∧
      (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) = (U k : Set (A k)) := by
  rintro ⟨e, he, himg⟩
  have hfst : e.fst * e.fst = e.fst := congr_arg TrivSqZeroExt.fst he
  have hcases : e.fst = 0 ∨ e.fst = 1 := by
    have hmul : e.fst * (e.fst - 1) = 0 := by
      rw [mul_sub, mul_one, hfst, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hcases with he0 | he1
  · have hu_in : u k ∈ (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
      rw [himg]
      exact Ideal.subset_span rfl
    rcases hu_in with ⟨x, hx, hxe⟩
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [mem_U_iff] at ha
    rw [mem_V_iff] at hb
    have h0 : (a + b) * e = 0 := by
      ext <;> simp [ha.1, hb.1, he0]
    dsimp only at hxe
    rw [h0] at hxe
    have h1 : (u k).snd.1 = (0 : k) := congr_arg (fun z : A k => z.snd.1) hxe.symm
    simp [u] at h1
  · have hv_sup : v k ∈ (U k ⊔ V k : Ideal (A k)) :=
      Submodule.mem_sup_right (Ideal.subset_span rfl)
    have hve_in : v k * e ∈ (U k : Set (A k)) := by
      rw [← himg]
      exact ⟨v k, hv_sup, rfl⟩
    have hve : v k * e = v k := by
      ext <;> simp [v, he1]
    rw [hve] at hve_in
    change v k ∈ U k at hve_in
    rw [mem_U_iff] at hve_in
    simp [v] at hve_in

end OMA.Proof_mo_419963

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  exact ⟨OMA.Proof_mo_419963.isAtom_U k, OMA.Proof_mo_419963.isAtom_V k,
    OMA.Proof_mo_419963.disjoint_U_V k, OMA.Proof_mo_419963.no_splitting_idempotent k⟩
