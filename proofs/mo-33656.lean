import OMAStatements.S_mo_33656
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Basic

namespace Mo33656

open Cardinal Ordinal

private lemma counterexample : ¬ (type_of% @OMA.S_mo_33656.main) := by
  rintro ⟨I, _, hneI, hdirI, G, ptG, trG, htrG_id, htrG_comp, htrG_pt, hgen⟩
  let c : Cardinal.{0} := max Cardinal.aleph0 (Cardinal.mk (Σ i : I, G i))
  let κ : Cardinal.{0} := Order.succ c
  have hreg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  let J : Type := κ.ord.ToType
  have htypeJ : Ordinal.type (· < · : J → J → Prop) = κ.ord := Ordinal.type_toType κ.ord
  have hneJ : Nonempty J := by
    rw [← Ordinal.type_ne_zero_iff_nonempty (r := (· < · : J → J → Prop)), htypeJ]
    exact hreg.ord_pos.ne'
  have hdirJ : ∀ j₁ j₂ : J, ∃ j₃ : J, j₁ ≤ j₃ ∧ j₂ ≤ j₃ :=
    fun j₁ j₂ => ⟨max j₁ j₂, le_max_left _ _, le_max_right _ _⟩
  let X : J → Type := fun j => Option { k : J // j ≤ k }
  let ptX : ∀ j, X j := fun _ => none
  let trX : ∀ {j₁ j₂ : J}, j₁ ≤ j₂ → X j₂ → X j₁ := fun h o =>
    match o with
    | none => none
    | some ⟨k, hk⟩ => some ⟨k, le_trans h hk⟩
  have htrX_id : ∀ j x, trX (le_refl j) x = x := by
    intro j x
    cases x with
    | none => rfl
    | some v => rfl
  have htrX_comp : ∀ {j₁ j₂ j₃} (h₁ : j₁ ≤ j₂) (h₂ : j₂ ≤ j₃) x,
      trX h₁ (trX h₂ x) = trX (le_trans h₁ h₂) x := by
    intro j₁ j₂ j₃ h₁ h₂ x
    cases x with
    | none => rfl
    | some v => rfl
  have htrX_pt : ∀ {j₁ j₂} (h : j₁ ≤ j₂), trX h (ptX j₂) = ptX j₁ := fun _ => rfl
  have hX_nonzero : ∃ j : J, ∀ j' (h : j ≤ j'), ∃ x : X j', trX h x ≠ ptX j := by
    obtain ⟨j₀⟩ := hneJ
    refine ⟨j₀, fun j' h => ⟨some ⟨j', le_rfl⟩, ?_⟩⟩
    exact Option.some_ne_none _
  obtain ⟨idx, f, hf_pt, hf_compat, j₀, hj₀⟩ :=
    hgen J inferInstance hneJ hdirJ X ptX trX htrX_id htrX_comp htrX_pt hX_nonzero
  let i₀ : I := idx j₀
  let g : G i₀ → Ordinal.{0} := fun x =>
    match f j₀ x with
    | none => Ordinal.typein (· < · : J → J → Prop) j₀
    | some ⟨k, _⟩ => Ordinal.typein (· < · : J → J → Prop) k
  have hg_lt : ∀ x : G i₀, g x < κ.ord := by
    intro x
    dsimp only [g]
    cases hfx : f j₀ x with
    | none =>
      exact lt_of_lt_of_eq (Ordinal.typein_lt_type (· < · : J → J → Prop) j₀) htypeJ
    | some v =>
      exact lt_of_lt_of_eq (Ordinal.typein_lt_type (· < · : J → J → Prop) v.1) htypeJ
  have hcard : #(G i₀) < κ.ord.cof := by
    rw [hreg.cof_ord]
    have hle1 : #(G i₀) ≤ #(Σ i : I, G i) :=
      Cardinal.mk_le_of_injective (f := fun x => (⟨i₀, x⟩ : Σ i : I, G i))
        (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    have hle2 : #(Σ i : I, G i) ≤ c := le_max_right _ _
    exact lt_of_le_of_lt (le_trans hle1 hle2) (Order.lt_succ c)
  have hs_lt : (⨆ x : G i₀, g x + 1) < κ.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hcard hg_lt
  let s : Ordinal.{0} := ⨆ x : G i₀, g x + 1
  have hbdd : BddAbove (Set.range fun x : G i₀ => g x + 1) :=
    ⟨κ.ord, by
      rintro _ ⟨x, rfl⟩
      exact (Order.succ_le_of_lt (hg_lt x))⟩
  have hg_lt_s : ∀ x : G i₀, g x < s := by
    intro x
    have h1 : g x < g x + 1 := Order.lt_succ (g x)
    have h2 : g x + 1 ≤ s := le_ciSup hbdd x
    exact lt_of_lt_of_le h1 h2
  let j₁ : J := Ordinal.enum (· < · : J → J → Prop) ⟨s, by rw [htypeJ]; exact hs_lt⟩
  have htypein_j1 : Ordinal.typein (· < · : J → J → Prop) j₁ = s :=
    Ordinal.typein_enum (· < · : J → J → Prop) (by rw [htypeJ]; exact hs_lt)
  have hj0_le_j1 : j₀ ≤ j₁ := by
    have hpt_g : g (ptG i₀) = Ordinal.typein (· < · : J → J → Prop) j₀ := by
      dsimp only [g]
      have h := hf_pt j₀
      change f j₀ (ptG i₀) = none at h
      rw [h]
    have hlt : Ordinal.typein (· < · : J → J → Prop) j₀ <
        Ordinal.typein (· < · : J → J → Prop) j₁ := by
      rw [← hpt_g, htypein_j1]
      exact hg_lt_s (ptG i₀)
    exact le_of_lt ((Ordinal.typein_lt_typein (· < · : J → J → Prop)).mp hlt)
  obtain ⟨i, h₁, h₂, hcomm⟩ := hf_compat hj0_le_j1
  obtain ⟨z, hz⟩ := hj₀ i h₁
  have hcomm_z := hcomm z
  cases hfz : f j₀ (trG h₁ z) with
  | none => exact hz hfz
  | some v =>
    have hlt_k : v.1 < j₁ := by
      have hv_g : g (trG h₁ z) = Ordinal.typein (· < · : J → J → Prop) v.1 := by
        dsimp only [g]
        rw [hfz]
      have hlt : Ordinal.typein (· < · : J → J → Prop) v.1 <
          Ordinal.typein (· < · : J → J → Prop) j₁ := by
        rw [← hv_g, htypein_j1]
        exact hg_lt_s (trG h₁ z)
      exact (Ordinal.typein_lt_typein (· < · : J → J → Prop)).mp hlt
    rw [hfz] at hcomm_z
    cases hf1 : f j₁ (trG h₂ z) with
    | none =>
      rw [hf1] at hcomm_z
      change (none : X j₀) = some v at hcomm_z
      cases hcomm_z
    | some w =>
      rw [hf1] at hcomm_z
      change some ⟨w.1, le_trans hj0_le_j1 w.2⟩ = some v at hcomm_z
      have hwk : w.1 = v.1 := congrArg Subtype.val (Option.some.inj hcomm_z)
      have hj1_le : j₁ ≤ v.1 := hwk ▸ w.2
      exact not_lt_of_ge hj1_le hlt_k

end Mo33656

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := Mo33656.counterexample
