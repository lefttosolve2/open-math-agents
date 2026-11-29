import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R11.H2.R1.H3.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of 4-Partite Complex Rainbow Extraction via Exact 4-Coloring Averaging

Original proof of `OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R3.H1`:

Average over all 4-colorings `f : ↥Z → Fin 4`. For any fixed `F ∈ Q` (`F ⊆ Z`, `|F| = 4`),
splitting `↥Z → Fin 4` as `(↥F → Fin 4) × (↥(Z \ F) → Fin 4)` shows that `F` meets every color
class once iff `f|_F : ↥F → Fin 4` is bijective. Since `4! = 24` of the `4^4 = 256` maps
`Fin 4 → Fin 4` are bijective (`24 / 256 = 3 / 32`), double counting gives
`32 * ∑ f, |Q_rainbow(f)| = 3 * |Q| * 4^|Z|`, and pigeonhole produces a 4-coloring whose color
classes `Zp` and rainbow subfamily `Q'` satisfy `3 * |Q| ≤ 32 * |Q'|`.
-/

namespace OMA.Proof_Erdos101_R11_H2_R1_H3_R3_H1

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
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.comp e.symm.bijective⟩
    · intro g1 _ g2 _ h
      funext x; have := congrFun h (e x); simpa using this
    · intro σ hσ
      refine ⟨σ ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hσ).2.comp e.bijective⟩, ?_⟩
      funext i; simp
  rw [heq, card_bijective_fin4]

lemma split_coloring_card {α : Type*} [DecidableEq α] {Z A : Finset α}
    (hAZ : A ⊆ Z) (hA : A.card = 4) :
    32 * (Finset.univ.filter (fun f : ↥Z → Fin 4 =>
      Function.Bijective (fun x : ↥A => f ⟨x.1, hAZ x.2⟩))).card =
    3 * Fintype.card (↥Z → Fin 4) := by
  let split : (↥Z → Fin 4) ≃ (↥A → Fin 4) × (↥(Z \ A) → Fin 4) :=
    { toFun := fun f =>
        (fun x => f ⟨x.1, hAZ x.2⟩, fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun gh z =>
        if hz : z.1 ∈ A then gh.1 ⟨z.1, hz⟩ else gh.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
      left_inv := fun f => by funext z; by_cases hz : z.1 ∈ A <;> simp [hz]
      right_inv := fun ⟨g, h⟩ => by
        refine Prod.ext ?_ ?_
        · funext x; simp [x.2]
        · funext y; have hnot : y.1 ∉ A := (Finset.mem_sdiff.mp y.2).2; simp [hnot] }
  have htot : Fintype.card (↥Z → Fin 4) = 256 * Fintype.card (↥(Z \ A) → Fin 4) := by
    rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hA]
    norm_num
  have hgood :
      (Finset.univ.filter (fun f : ↥Z → Fin 4 =>
        Function.Bijective (fun x : ↥A => f ⟨x.1, hAZ x.2⟩))).card =
      24 * Fintype.card (↥(Z \ A) → Fin 4) := by
    have hbij :
        (Finset.univ.filter (fun f : ↥Z → Fin 4 =>
          Function.Bijective (fun x : ↥A => f ⟨x.1, hAZ x.2⟩))).card =
        ((Finset.univ.filter (fun g : ↥A → Fin 4 => Function.Bijective g)) ×ˢ
          (Finset.univ : Finset (↥(Z \ A) → Fin 4))).card := by
      refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩
      · intro f1 _ f2 _ h; exact split.injective h
      · intro gh hgh
        obtain ⟨hg, _⟩ := Finset.mem_product.mp hgh
        refine ⟨split.symm gh, ?_, split.apply_symm_apply gh⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (fun x : ↥A => split.symm gh ⟨x.1, hAZ x.2⟩) = gh.1 := by
          funext x; exact congrFun (congrArg Prod.fst (split.apply_symm_apply gh)) x
        rw [heq]; exact (Finset.mem_filter.mp hg).2
    rw [hbij, Finset.card_product, card_bijective_of_card_four hA, Finset.card_univ]
  rw [hgood, htot]; ring

end OMA.Proof_Erdos101_R11_H2_R1_H3_R3_H1

open Finset OMA.Proof_Erdos101_R11_H2_R1_H3_R3_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R3.H1 := by
  intro Z Q hQ4
  let part : (↥Z → Fin 4) → Fin 4 → Finset ℂ :=
    fun f i => Z.filter (fun z => ∃ h : z ∈ Z, f ⟨z, h⟩ = i)
  let rainbow : (↥Z → Fin 4) → Finset ℂ → Prop :=
    fun f F => ∀ i : Fin 4, (F ∩ part f i).card = 1
  have hrb_iff : ∀ (f : ↥Z → Fin 4) (F : Finset ℂ) (hF : F ∈ Q),
      (rainbow f F ↔
        Function.Bijective (fun x : ↥F => f ⟨x.1, (hQ4 F hF).1 x.2⟩)) := by
    intro f F hF
    let g : ↥F → Fin 4 := fun x => f ⟨x.1, (hQ4 F hF).1 x.2⟩
    have hfib : ∀ i : Fin 4,
        (F ∩ part f i).card = (Finset.univ.filter (fun x : ↥F => g x = i)).card := by
      intro i
      refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_inter.mp hz).1⟩) ?_ ?_ ?_
      · intro z hz
        obtain ⟨_, _, hfi⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
      · intro z1 _ z2 _ h; exact congrArg Subtype.val h
      · intro x hx
        have hgi : g x = i := (Finset.mem_filter.mp hx).2
        have hxZ : x.1 ∈ Z := (hQ4 F hF).1 x.2
        refine ⟨x.1, Finset.mem_inter.mpr ⟨x.2, Finset.mem_filter.mpr ⟨hxZ, hxZ, hgi⟩⟩, ?_⟩
        ext; rfl
    constructor
    · intro hrb
      have hsurj : Function.Surjective g := by
        intro i
        have hc : (Finset.univ.filter (fun x : ↥F => g x = i)).card = 1 := by
          rw [← hfib i]; exact hrb i
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
        have hxm : x ∈ Finset.univ.filter (fun x : ↥F => g x = i) := by rw [hx]; simp
        exact ⟨x, (Finset.mem_filter.mp hxm).2⟩
      have hcard_eq : Fintype.card ↥F = Fintype.card (Fin 4) := by simp [(hQ4 F hF).2]
      exact (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard_eq⟩
    · intro hbij i
      rw [hfib i]
      obtain ⟨x0, hx0⟩ := hbij.2 i
      have hsing : Finset.univ.filter (fun x : ↥F => g x = i) = {x0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hbij.1 (h.trans hx0.symm), fun h => h ▸ hx0⟩
      rw [hsing, Finset.card_singleton]
  have hsum_eq :
      32 * (∑ f : ↥Z → Fin 4, (Q.filter (rainbow f)).card) =
      3 * Q.card * Fintype.card (↥Z → Fin 4) := by
    have hswap :
        (∑ f : ↥Z → Fin 4, (Q.filter (rainbow f)).card) =
        ∑ F ∈ Q, (Finset.univ.filter (fun f : ↥Z → Fin 4 => rainbow f F)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have heach : ∀ F ∈ Q,
        32 * (Finset.univ.filter (fun f : ↥Z → Fin 4 => rainbow f F)).card =
        3 * Fintype.card (↥Z → Fin 4) := by
      intro F hF
      have hfil :
          Finset.univ.filter (fun f : ↥Z → Fin 4 => rainbow f F) =
          Finset.univ.filter (fun f : ↥Z → Fin 4 =>
            Function.Bijective (fun x : ↥F => f ⟨x.1, (hQ4 F hF).1 x.2⟩)) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hrb_iff f F hF
      rw [hfil]
      exact split_coloring_card (hQ4 F hF).1 (hQ4 F hF).2
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]; ring
  have hex_f : ∃ f : ↥Z → Fin 4, 3 * Q.card ≤ 32 * (Q.filter (rainbow f)).card := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (↥Z → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun f _ => hall f
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_eq] at hlt
    have : 3 * Q.card * Fintype.card (↥Z → Fin 4) = Fintype.card (↥Z → Fin 4) * (3 * Q.card) := by ring
    omega
  obtain ⟨f, hf⟩ := hex_f
  refine ⟨part f, Q.filter (rainbow f), fun i => Finset.filter_subset _ Z,
    Finset.filter_subset _ Q, ?_, ?_, hf, fun F hF => (Finset.mem_filter.mp hF).2⟩
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    exact ⟨fun ⟨_, hzZ, _⟩ => hzZ, fun hzZ => ⟨f ⟨z, hzZ⟩, hzZ, hzZ, rfl⟩⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    obtain ⟨_, _, e1⟩ := Finset.mem_filter.mp hzi
    obtain ⟨_, _, e2⟩ := Finset.mem_filter.mp hzj
    exact hij (e1.symm.trans e2)
