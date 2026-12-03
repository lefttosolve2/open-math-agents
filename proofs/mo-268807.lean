import OMAStatements.S_mo_268807
import Mathlib

namespace OMA.S_mo_268807.Proof

private def group (g i : ℕ) : Finset ℕ :=
  (Finset.range g).image (fun j => i * g + j)

private lemma mem_group_iff {g i x : ℕ} (hg : 0 < g) :
    x ∈ group g i ↔ x / g = i := by
  simp only [group, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt hj, add_zero]
  · intro h
    refine ⟨x % g, Nat.mod_lt x hg, ?_⟩
    rw [← h, Nat.mul_comm, Nat.div_add_mod]

private lemma card_group {g i : ℕ} : (group g i).card = g := by
  rw [group, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

private lemma disjoint_group {g i i' : ℕ} (hg : 0 < g) (h : i ≠ i') :
    Disjoint (group g i) (group g i') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_group_iff hg] at hx hx'
  exact h (hx.symm.trans hx')

private lemma biUnion_group_injective {g : ℕ} (hg : 0 < g) :
    Function.Injective (fun I : Finset ℕ => I.biUnion (group g)) := by
  intro I J hIJ
  ext i
  have h1 : ∀ K : Finset ℕ, i ∈ K ↔ i * g ∈ K.biUnion (group g) := by
    intro K
    simp only [Finset.mem_biUnion, mem_group_iff hg]
    constructor
    · intro hi
      exact ⟨i, hi, Nat.mul_div_cancel i hg⟩
    · rintro ⟨i', hi', hdiv⟩
      rw [Nat.mul_div_cancel i hg] at hdiv
      exact hdiv ▸ hi'
  dsimp only at hIJ
  rw [h1 I, h1 J, hIJ]

private lemma choose_two_mul_ge_sq : ∀ g : ℕ, 4 ≤ g → g * g ≤ Nat.choose (2 * g) g := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * Nat.choose (2 * k) k ≤ Nat.choose (2 * (k + 1)) (k + 1) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this
      rw [hsym]
      cases k with
      | zero => omega
      | succ m =>
        have h2 : Nat.choose (2 * (m + 1) + 1) (m + 1) =
            Nat.choose (2 * (m + 1)) m + Nat.choose (2 * (m + 1)) (m + 1) :=
          Nat.choose_succ_succ (2 * (m + 1)) m
        omega
    nlinarith

end OMA.S_mo_268807.Proof

theorem OMA.solution : type_of% @OMA.S_mo_268807.main := by
  rintro ⟨c, hc, N, hN⟩
  set g : ℕ := max (max N 5) (Nat.ceil (2 / c) + 1)
  have hg5 : 5 ≤ g := le_trans (le_max_right N 5) (le_max_left _ _)
  have hgN : N ≤ g := le_trans (le_max_left N 5) (le_max_left _ _)
  have hg0 : 0 < g := by omega
  have hgc : 2 / c < (g : ℝ) := by
    have h1 : (Nat.ceil (2 / c) : ℝ) + 1 ≤ (g : ℝ) := by
      exact_mod_cast le_max_right (max N 5) (Nat.ceil (2 / c) + 1)
    linarith [Nat.le_ceil (2 / c)]
  set k : ℕ := g * g
  set m : ℕ := Nat.choose (2 * g) g
  have hkm : k ≤ m := OMA.S_mo_268807.Proof.choose_two_mul_ge_sq g (by omega)
  have hNk : N ≤ k := le_trans hgN (Nat.le_mul_self g)
  have hNm : N ≤ m := le_trans hNk hkm
  set A : Finset (Finset ℕ) :=
    ((Finset.range (2 * g)).powersetCard g).image
      (fun I => I.biUnion (OMA.S_mo_268807.Proof.group g))
  have hAcard : A.card = m := by
    rw [Finset.card_image_of_injective _ (OMA.S_mo_268807.Proof.biUnion_group_injective hg0),
      Finset.card_powersetCard, Finset.card_range]
  have hAS : ∀ S ∈ A, S.card = k := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨I, hI, rfl⟩
    have hIcard : I.card = g := (Finset.mem_powersetCard.mp hI).2
    rw [Finset.card_biUnion (fun i _ j _ hij => OMA.S_mo_268807.Proof.disjoint_group hg0 hij)]
    simp [OMA.S_mo_268807.Proof.card_group, hIcard, k]
  obtain ⟨B, hB⟩ := hN m k hNm hNk hkm A hAcard hAS
  have hcard_le : (OMA.S_mo_268807.singletons A B).card ≤ 2 * g := by
    have hmaps : Set.MapsTo (fun x => x / g)
        (OMA.S_mo_268807.singletons A B : Set ℕ) (Finset.range (2 * g) : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, OMA.S_mo_268807.singletons, Finset.mem_filter] at hx
      rcases hx.2 with ⟨S, hS, hSB⟩
      have hxS : x ∈ S := by
        have : x ∈ S ∩ B := by rw [hSB]; exact Finset.mem_singleton_self x
        exact (Finset.mem_inter.mp this).1
      rcases Finset.mem_image.mp hS with ⟨I, hI, rfl⟩
      rcases Finset.mem_biUnion.mp hxS with ⟨i, hiI, hxi⟩
      rw [OMA.S_mo_268807.Proof.mem_group_iff hg0] at hxi
      have hiR : i ∈ Finset.range (2 * g) := (Finset.mem_powersetCard.mp hI).1 hiI
      simpa [hxi] using hiR
    have hinj : Set.InjOn (fun x => x / g) (OMA.S_mo_268807.singletons A B : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, OMA.S_mo_268807.singletons, Finset.mem_filter] at hx hy
      rcases hx.2 with ⟨S, hS, hSB⟩
      have hxS : x ∈ S := by
        have : x ∈ S ∩ B := by rw [hSB]; exact Finset.mem_singleton_self x
        exact (Finset.mem_inter.mp this).1
      rcases Finset.mem_image.mp hS with ⟨I, hI, rfl⟩
      rcases Finset.mem_biUnion.mp hxS with ⟨i, hiI, hxi⟩
      rw [OMA.S_mo_268807.Proof.mem_group_iff hg0] at hxi
      have hyS : y ∈ I.biUnion (OMA.S_mo_268807.Proof.group g) := by
        refine Finset.mem_biUnion.mpr ⟨i, hiI, ?_⟩
        rw [OMA.S_mo_268807.Proof.mem_group_iff hg0]
        exact hxy.symm.trans hxi
      have hyinter : y ∈ I.biUnion (OMA.S_mo_268807.Proof.group g) ∩ B :=
        Finset.mem_inter.mpr ⟨hyS, hy.1⟩
      rw [hSB, Finset.mem_singleton] at hyinter
      exact hyinter.symm
    have := Finset.card_le_card_of_injOn (fun x => x / g) hmaps hinj
    simpa using this
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := le_trans (le_trans (show 1 ≤ g by omega) (Nat.le_mul_self g)) hkm
    exact_mod_cast this
  have hrpow : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow hm1 (by positivity)
  have h1 : c * (k : ℝ) ≤ c * (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hck : 0 ≤ c * (k : ℝ) := by positivity
    nlinarith
  have h2 : ((OMA.S_mo_268807.singletons A B).card : ℝ) ≤ 2 * (g : ℝ) := by
    exact_mod_cast hcard_le
  have h3 : 2 < c * (g : ℝ) := by
    have := (div_lt_iff₀ hc).mp hgc
    linarith
  have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
  have h4 : 2 * (g : ℝ) < c * (k : ℝ) := by
    have hkcast : (k : ℝ) = (g : ℝ) * (g : ℝ) := by simp [k]
    rw [hkcast]
    nlinarith
  linarith
