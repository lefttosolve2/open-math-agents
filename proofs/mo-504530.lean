import OMAStatements.S_mo_504530
import Mathlib

/-!
# Proof of MO 504530: Feasibility of the 27-card trick with a 52-card deck

Defines the `(27, 26)`-biregular bipartite neighborhood `neigh : (Fin 27 ↪ Fin 52) → Finset (Fin 27 × (Fin 26 ↪ Fin 52))`
mapping each row `a` to the `27` magician views `(i, a ∘ i.succAbove)`. For any subset `s` of rows and
any view `r = (i, b)`, evaluation `a ↦ a i` injects `{a ∈ s | r ∈ neigh a}` into `Finset.univ \ image b`,
bounding every right fiber by `26` and giving `27 * s.card ≤ 26 * (s.biUnion neigh).card`.
Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) yields an injective
assignment `f`, from which `assistant` and `magician := invFun f` follow immediately.
-/

namespace OMA.S_mo_504530_Proof

open Classical

private abbrev L := Fin 27 ↪ Fin 52
private abbrev R := Fin 27 × (Fin 26 ↪ Fin 52)

private noncomputable def neigh (a : L) : Finset R :=
  Finset.univ.image fun i : Fin 27 =>
    (i, ⟨fun j => a (i.succAbove j), a.injective.comp (Fin.succAbove_right_injective)⟩)

private lemma card_neigh (a : L) : (neigh a).card = 27 := by
  rw [neigh, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    exact (Prod.ext_iff.mp h).1

private lemma card_filter_le (s : Finset L) (r : R) :
    (s.filter (fun a => r ∈ neigh a)).card ≤ 26 := by
  rcases r with ⟨i, b⟩
  let S : Finset (Fin 52) := Finset.univ \ Finset.univ.image b
  have hScard : S.card = 26 := by
    have himg : (Finset.univ.image b).card = 26 := by
      rw [Finset.card_image_of_injective _ b.injective]
      simp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, himg]
  suffices h : (s.filter (fun a => (i, b) ∈ neigh a)).card ≤ S.card from h.trans hScard.le
  refine Finset.card_le_card_of_injOn (fun a : L => a i) ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, neigh, Finset.mem_image] at ha
    rcases ha.2 with ⟨i', _, hi'⟩
    have hi_eq : i' = i := (Prod.ext_iff.mp hi').1
    subst hi_eq
    have hb_eq : (fun j : Fin 26 => a (i'.succAbove j)) = b :=
      congrArg DFunLike.coe (Prod.ext_iff.mp hi').2
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨j, _, hj⟩
    have hja : a (i'.succAbove j) = a i' := (congrFun hb_eq j).trans hj
    exact Fin.succAbove_ne i' j (a.injective hja)
  · intro a₁ ha₁ a₂ ha₂ hval
    rw [Finset.mem_coe, Finset.mem_filter, neigh, Finset.mem_image] at ha₁ ha₂
    rcases ha₁.2 with ⟨i₁, _, hi₁⟩
    rcases ha₂.2 with ⟨i₂, _, hi₂⟩
    have h1 : i₁ = i := (Prod.ext_iff.mp hi₁).1
    have h2 : i₂ = i := (Prod.ext_iff.mp hi₂).1
    subst i₁; subst i₂
    have hb₁ : (fun j : Fin 26 => a₁ (i.succAbove j)) = b :=
      congrArg DFunLike.coe (Prod.ext_iff.mp hi₁).2
    have hb₂ : (fun j : Fin 26 => a₂ (i.succAbove j)) = b :=
      congrArg DFunLike.coe (Prod.ext_iff.mp hi₂).2
    refine DFunLike.ext a₁ a₂ fun x => ?_
    by_cases hxi : x = i
    · subst hxi; exact hval
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
      exact (congrFun hb₁ j).trans (congrFun hb₂ j).symm

private lemma exists_injection : ∃ f : L → R, Function.Injective f ∧ ∀ a, f a ∈ neigh a := by
  have hHall : ∀ s : Finset L, s.card ≤ (s.biUnion neigh).card := by
    intro s
    have h1 : (∑ a ∈ s, (neigh a).card) = 27 * s.card := by
      simp [card_neigh, Nat.mul_comm]
    have h2 : (∑ a ∈ s, (neigh a).card) =
        ∑ r ∈ s.biUnion neigh, (s.filter (fun a => r ∈ neigh a)).card := by
      simp_rw [Finset.card_eq_sum_ones]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨a, r⟩ hp
        rw [Finset.mem_sigma] at hp ⊢
        exact ⟨Finset.mem_biUnion.mpr ⟨a, hp.1, hp.2⟩, Finset.mem_filter.mpr ⟨hp.1, hp.2⟩⟩
      · intro ⟨a₁, r₁⟩ _ ⟨a₂, r₂⟩ _ h
        cases h
        rfl
      · intro ⟨r, a⟩ hr
        rw [Finset.mem_sigma, Finset.mem_filter] at hr
        exact ⟨⟨a, r⟩, Finset.mem_sigma.mpr ⟨hr.2.1, hr.2.2⟩, rfl⟩
      · intro _ _; rfl
    have h3 : (∑ r ∈ s.biUnion neigh, (s.filter (fun a => r ∈ neigh a)).card) ≤
        26 * (s.biUnion neigh).card := by
      calc ∑ r ∈ s.biUnion neigh, (s.filter (fun a => r ∈ neigh a)).card
          ≤ ∑ _r ∈ s.biUnion neigh, 26 := Finset.sum_le_sum fun r _ => card_filter_le s r
        _ = 26 * (s.biUnion neigh).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' neigh).mp hHall

end OMA.S_mo_504530_Proof

section
open Classical OMA.S_mo_504530_Proof

theorem OMA.solution : type_of% @OMA.S_mo_504530.main := by
  obtain ⟨f, hfinj, hfmem⟩ := exists_injection
  have : Nonempty L := ⟨⟨fun i => ⟨i.1, by omega⟩, fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  let assistant : (Fin 27 ↪ Fin 52) → Fin 27 := fun a => (f a).1
  let magician : Fin 27 → (Fin 26 → Fin 52) → Fin 52 := fun i b =>
    if hb : Function.Injective b then (Function.invFun f (i, ⟨b, hb⟩)) i else 0
  refine ⟨assistant, magician, fun a => ?_⟩
  have hmem := hfmem a
  simp only [neigh, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨i, hi⟩
  have hi_eq : i = assistant a := (Prod.ext_iff.mp hi).1
  subst hi_eq
  have hb_inj : Function.Injective (fun j => a ((assistant a).succAbove j)) :=
    a.injective.comp Fin.succAbove_right_injective
  have hfa : f a = (assistant a, ⟨fun j => a ((assistant a).succAbove j), hb_inj⟩) := by
    ext1
    · rfl
    · exact (Prod.ext_iff.mp hi).2.symm
  simp only [magician, dif_pos hb_inj]
  rw [← hfa, Function.leftInverse_invFun hfinj a]

end
