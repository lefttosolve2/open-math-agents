import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R9.H2.R2.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative Complete-4-Vector 3D Central-Plane Minimum-Degree Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R2.H1`:

1. **Invariant-preserving iterative peeling (`peel_planes_ind`)**: set `τ = (ε / 2) * |V|`. By
   strong induction on `|A|`, whenever some vector `v ∈ A` lies on strictly fewer than `τ` central
   planes of `M`, erasing `v` from `A` and deleting all planes `w ∈ M` orthogonal to `v` preserves
   the complete-trace invariant `∀ w ∈ M, V.filter (w · u = 0) ⊆ A` and the loss bound
   `|W| - |M| ≤ τ * (|V| - |A|)`.
2. **Surviving density and complete 4-vector traces**: upon termination,
   `|M| ≥ ε * |V|^2 - (ε / 2) * |V|^2 = (ε / 2) * |V|^2`, every `w ∈ M` retains all 4 of its
   orthogonal vectors inside `A`, and every `v ∈ A` has degree `≥ τ`.
3. **Quadratic core-size lower bound**: applying `central_plane_pair_packing` to `(A, M)` gives
   `12 * |M| ≤ |A| * (|A| - 1) ≤ |A|^2`, yielding `(6 * ε) * |V|^2 ≤ |A|^2`.
-/

namespace OMA.Proof_Erdos101_R9_H2_R2_H2_R2_H1

open Finset
open scoped Classical

lemma peel_planes_ind (V W : Finset (Fin 3 → ℝ)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A M : Finset (Fin 3 → ℝ)),
      A.card = m →
      A ⊆ V → M ⊆ W →
      (∀ w ∈ M, V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) ⊆ A) →
      (W.card : ℝ) - (M.card : ℝ) ≤ τ * ((V.card : ℝ) - (A.card : ℝ)) →
      ∃ (V' W' : Finset (Fin 3 → ℝ)),
        V' ⊆ A ∧ W' ⊆ M ∧
        (∀ w ∈ W', V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) ⊆ V') ∧
        (W.card : ℝ) - (W'.card : ℝ) ≤ τ * ((V.card : ℝ) - (V'.card : ℝ)) ∧
        (∀ v ∈ V', τ ≤
          ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAV hMW htrace hinv
    by_cases hlow : ∃ v ∈ A,
        ((M.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ) < τ
    · obtain ⟨v₀, hv₀, hlt⟩ := hlow
      set A' := A.erase v₀
      set M' := M.filter (fun w => ¬ (w 0 * v₀ 0 + w 1 * v₀ 1 + w 2 * v₀ 2 = 0))
      have hdrop : A'.card + 1 = A.card := Finset.card_erase_add_one hv₀
      have hm' : A'.card < m := by omega
      have hsplit : (M.filter (fun w => w 0 * v₀ 0 + w 1 * v₀ 1 + w 2 * v₀ 2 = 0)).card +
          M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M)
          (p := fun w => w 0 * v₀ 0 + w 1 * v₀ 1 + w 2 * v₀ 2 = 0)
      have hsplitR : ((M.filter (fun w => w 0 * v₀ 0 + w 1 * v₀ 1 + w 2 * v₀ 2 = 0)).card : ℝ) +
          (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (A'.card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (W.card : ℝ) - (M'.card : ℝ) ≤ τ * ((V.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv
        linarith
      have htrace' : ∀ w ∈ M',
          V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) ⊆ A' := by
        intro w hw v hv
        obtain ⟨hwM, hv₀_not⟩ := Finset.mem_filter.mp hw
        have hvA : v ∈ A := htrace w hwM hv
        have hvdot : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := (Finset.mem_filter.mp hv).2
        have hvne : v ≠ v₀ := fun h => hv₀_not (h ▸ hvdot)
        exact Finset.mem_erase.mpr ⟨hvne, hvA⟩
      obtain ⟨V', W', hV'sub, hW'sub, hV'tr, hV'inv, hdeg⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset v₀ A).trans hAV)
          ((Finset.filter_subset _ M).trans hMW) htrace' hinv'
      exact ⟨V', W', hV'sub.trans (Finset.erase_subset v₀ A),
        hW'sub.trans (Finset.filter_subset _ M), hV'tr, hV'inv, hdeg⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htrace, hinv, hlow⟩

end OMA.Proof_Erdos101_R9_H2_R2_H2_R2_H1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R2.H1 := by
  intro ε hε _ V W hVne0 hVindep hW4 hWindep hWcard
  have hinv0 : (W.card : ℝ) - (W.card : ℝ) ≤
      ((ε / 2) * (V.card : ℝ)) * ((V.card : ℝ) - (V.card : ℝ)) := by
    simp
  obtain ⟨V', W', hV'sub, hW'sub, htr, hinv, hdeg⟩ :=
    OMA.Proof_Erdos101_R9_H2_R2_H2_R2_H1.peel_planes_ind V W ((ε / 2) * (V.card : ℝ)) V.card
      V W rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ V) hinv0
  have hW'4 : ∀ w ∈ W',
      (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 := by
    intro w hw
    have hfilt : V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) =
        V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hvV', hdot⟩; exact ⟨hV'sub hvV', hdot⟩
      · rintro ⟨hvV, hdot⟩; exact ⟨htr w hw (Finset.mem_filter.mpr ⟨hvV, hdot⟩), hdot⟩
    rw [hfilt]
    exact (hW4 w (hW'sub hw)).2
  have hW'card : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ (ε / 2) * (V.card : ℝ) := by positivity
    have hprod_nn : (0 : ℝ) ≤ (ε / 2) * (V.card : ℝ) * (V'.card : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_pair_packing
    (fun v hv => hVne0 v (hV'sub hv))
    (fun u hu v hv => hVindep u (hV'sub hu) v (hV'sub hv))
    (fun w hw => ⟨(hW4 w (hW'sub hw)).1, hW'4 w hw⟩)
    (fun w1 h1 w2 h2 => hWindep w1 (hW'sub h1) w2 (hW'sub h2))
  have hpack_sq : 12 * W'.card ≤ V'.card ^ 2 := by
    have hle : V'.card * (V'.card - 1) ≤ V'.card * V'.card :=
      Nat.mul_le_mul_left V'.card (Nat.sub_le V'.card 1)
    rw [sq]
    exact hpack.trans hle
  have hpackR : (12 : ℝ) * (W'.card : ℝ) ≤ (V'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hV'sq : (6 * ε) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 := by linarith
  exact ⟨V', W', hV'sub, hW'sub, hW'4, hW'card, hV'sq, hdeg⟩
