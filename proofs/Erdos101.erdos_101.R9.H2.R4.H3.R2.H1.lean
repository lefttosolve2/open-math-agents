import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R9.H2.R4.H3.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of 4-Partite Rainbow Extraction in `ℝ³` via Exact 4-Coloring Averaging

Original proof of `OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R2.H1`:

Average over all 4-colorings `f : ↥V → Fin 4`. For any fixed 4-element incidence fiber
`A = V.filter (inc w)` (`|A| = 4`), decomposing `↥V → Fin 4` into `(↥A → Fin 4) × (↥(V \ A) → Fin 4)`
shows that `w` is rainbow under `f` iff `f|_A : ↥A → Fin 4` is bijective. Since there are
`4! = 24` bijections among `4^4 = 256` maps `Fin 4 → Fin 4`, every `w ∈ W` is rainbow for
exactly `24 * 4^(|V| - 4)` colorings, yielding the exact identity
`32 * ∑ f, |W_rainbow(f)| = 3 * |W| * 4^|V|`. Pigeonhole produces a 4-coloring whose color
classes `Vp : Fin 4 → Finset (Fin 3 → ℝ)` and rainbow subset `W' ⊆ W` satisfy
`3 * |W| ≤ 32 * |W'|`.
-/

namespace OMA.Proof_Erdos101_R9_H2_R4_H3_R2_H1

open Finset
open scoped BigOperators Classical

lemma card_bijective_fin4 :
    (Finset.univ.filter (fun σ : Fin 4 → Fin 4 => Function.Bijective σ)).card = 24 := by
  decide

lemma card_bijective_of_card_four {α : Type*} [DecidableEq α] {A : Finset α} (hA : A.card = 4) :
    (Finset.univ.filter (fun g : ↥A → Fin 4 => Function.Bijective g)).card = 24 := by
  have e : ↥A ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hA])
  have heq :
      (Finset.univ.filter (fun g : ↥A → Fin 4 => Function.Bijective g)).card =
      (Finset.univ.filter (fun σ : Fin 4 → Fin 4 => Function.Bijective σ)).card := by
    refine Finset.card_bij (fun g _ => g ∘ e.symm) ?_ ?_ ?_
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.mp hg).2.comp e.symm.bijective
    · intro g1 _ g2 _ h
      funext x
      have := congrFun h (e x)
      simpa using this
    · intro σ hσ
      refine ⟨σ ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hσ).2.comp e.bijective⟩, ?_⟩
      funext i
      simp
  rw [heq, card_bijective_fin4]

lemma split_coloring_card {α : Type*} [DecidableEq α] {V A : Finset α}
    (hAV : A ⊆ V) (hA : A.card = 4) :
    32 * (Finset.univ.filter (fun f : ↥V → Fin 4 =>
      Function.Bijective (fun x : ↥A => f ⟨x.1, hAV x.2⟩))).card =
    3 * Fintype.card (↥V → Fin 4) := by
  let split : (↥V → Fin 4) ≃ (↥A → Fin 4) × (↥(V \ A) → Fin 4) :=
    { toFun := fun f =>
        (fun x => f ⟨x.1, hAV x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun gh z =>
        if hz : z.1 ∈ A then gh.1 ⟨z.1, hz⟩ else gh.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
      left_inv := fun f => by
        funext z
        by_cases hz : z.1 ∈ A <;> simp [hz]
      right_inv := fun ⟨g, h⟩ => by
        refine Prod.ext ?_ ?_
        · funext x; simp [x.2]
        · funext y
          have hnot : y.1 ∉ A := (Finset.mem_sdiff.mp y.2).2
          simp [hnot] }
  have htot : Fintype.card (↥V → Fin 4) =
      256 * Fintype.card (↥(V \ A) → Fin 4) := by
    rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hA]
    norm_num
  have hgood :
      (Finset.univ.filter (fun f : ↥V → Fin 4 =>
        Function.Bijective (fun x : ↥A => f ⟨x.1, hAV x.2⟩))).card =
      24 * Fintype.card (↥(V \ A) → Fin 4) := by
    have hbij :
        (Finset.univ.filter (fun f : ↥V → Fin 4 =>
          Function.Bijective (fun x : ↥A => f ⟨x.1, hAV x.2⟩))).card =
        ((Finset.univ.filter (fun g : ↥A → Fin 4 => Function.Bijective g)) ×ˢ
          (Finset.univ : Finset (↥(V \ A) → Fin 4))).card := by
      refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩
      · intro f1 _ f2 _ h
        exact split.injective h
      · intro gh hgh
        obtain ⟨hg, _⟩ := Finset.mem_product.mp hgh
        refine ⟨split.symm gh, ?_, split.apply_symm_apply gh⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (fun x : ↥A => split.symm gh ⟨x.1, hAV x.2⟩) = gh.1 := by
          funext x
          have h1 := congrArg Prod.fst (split.apply_symm_apply gh)
          exact congrFun h1 x
        rw [heq]
        exact (Finset.mem_filter.mp hg).2
    rw [hbij, Finset.card_product, card_bijective_of_card_four hA, Finset.card_univ]
  rw [hgood, htot]
  ring

end OMA.Proof_Erdos101_R9_H2_R4_H3_R2_H1

open Finset OMA.Proof_Erdos101_R9_H2_R4_H3_R2_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R2.H1 := by
  intro V W hW4
  let inc : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop :=
    fun w v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let part : (↥V → Fin 4) → Fin 4 → Finset (Fin 3 → ℝ) :=
    fun f i => V.filter (fun v => ∃ h : v ∈ V, f ⟨v, h⟩ = i)
  let rainbow : (↥V → Fin 4) → (Fin 3 → ℝ) → Prop :=
    fun f w => ∀ i : Fin 4, ((part f i).filter (inc w)).card = 1
  have hrb_iff : ∀ (f : ↥V → Fin 4) (w : Fin 3 → ℝ), w ∈ W →
      (rainbow f w ↔
        Function.Bijective (fun x : ↥(V.filter (inc w)) =>
          f ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)) := by
    intro f w hw
    set A := V.filter (inc w)
    have hA4 : A.card = 4 := hW4 w hw
    let g : ↥A → Fin 4 := fun x => f ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
    have hfib : ∀ i : Fin 4,
        ((part f i).filter (inc w)).card = (Finset.univ.filter (fun x : ↥A => g x = i)).card := by
      intro i
      refine Finset.card_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_
      · obtain ⟨hvp, hvw⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvp).1, hvw⟩
      · intro v hv
        obtain ⟨hvp, _⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvV, _, hfi⟩ := Finset.mem_filter.mp hvp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
      · intro v1 _ v2 _ h
        exact congrArg Subtype.val h
      · intro x hx
        have hgi : g x = i := (Finset.mem_filter.mp hx).2
        obtain ⟨hxV, hxw⟩ := Finset.mem_filter.mp x.2
        refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxV, hxV, hgi⟩, hxw⟩, ?_⟩
        ext; rfl
    constructor
    · intro hrb
      have hsurj : Function.Surjective g := by
        intro i
        have hc : (Finset.univ.filter (fun x : ↥A => g x = i)).card = 1 := by
          rw [← hfib i]; exact hrb i
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
        have hxm : x ∈ Finset.univ.filter (fun x : ↥A => g x = i) := by rw [hx]; simp
        exact ⟨x, (Finset.mem_filter.mp hxm).2⟩
      have hcard_eq : Fintype.card ↥A = Fintype.card (Fin 4) := by simp [hA4]
      exact (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard_eq⟩
    · intro hbij i
      rw [hfib i]
      obtain ⟨x0, hx0⟩ := hbij.2 i
      have hsing : Finset.univ.filter (fun x : ↥A => g x = i) = {x0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hbij.1 (h.trans hx0.symm), fun h => h ▸ hx0⟩
      rw [hsing, Finset.card_singleton]
  have hsum_eq :
      32 * (∑ f : ↥V → Fin 4, (W.filter (rainbow f)).card) =
      3 * W.card * Fintype.card (↥V → Fin 4) := by
    have hswap :
        (∑ f : ↥V → Fin 4, (W.filter (rainbow f)).card) =
        ∑ w ∈ W, (Finset.univ.filter (fun f : ↥V → Fin 4 => rainbow f w)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have heach : ∀ w ∈ W,
        32 * (Finset.univ.filter (fun f : ↥V → Fin 4 => rainbow f w)).card =
        3 * Fintype.card (↥V → Fin 4) := by
      intro w hw
      have hfil :
          Finset.univ.filter (fun f : ↥V → Fin 4 => rainbow f w) =
          Finset.univ.filter (fun f : ↥V → Fin 4 =>
            Function.Bijective (fun x : ↥(V.filter (inc w)) =>
              f ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hrb_iff f w hw
      rw [hfil]
      exact split_coloring_card (Finset.filter_subset _ V) (hW4 w hw)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    ring
  have hex_f : ∃ f : ↥V → Fin 4, 3 * W.card ≤ 32 * (W.filter (rainbow f)).card := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (↥V → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    have hlt : ∑ f : ↥V → Fin 4, 32 * (W.filter (rainbow f)).card <
        ∑ _f : ↥V → Fin 4, 3 * W.card :=
      Finset.sum_lt_sum_of_nonempty hne fun f _ => hall f
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [hsum_eq] at hlt
    have : 3 * W.card * Fintype.card (↥V → Fin 4) = Fintype.card (↥V → Fin 4) * (3 * W.card) := by
      ring
    omega
  obtain ⟨f, hf⟩ := hex_f
  refine ⟨part f, W.filter (rainbow f), fun i => Finset.filter_subset _ V,
    Finset.filter_subset _ W, ?_, ?_, hf, fun w hw => (Finset.mem_filter.mp hw).2⟩
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    constructor
    · rintro ⟨_, hvV, _⟩; exact hvV
    · intro hvV; exact ⟨f ⟨v, hvV⟩, hvV, hvV, rfl⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
    obtain ⟨_, h1, e1⟩ := Finset.mem_filter.mp hvi
    obtain ⟨_, h2, e2⟩ := Finset.mem_filter.mp hvj
    exact hij (e1.symm.trans e2)
