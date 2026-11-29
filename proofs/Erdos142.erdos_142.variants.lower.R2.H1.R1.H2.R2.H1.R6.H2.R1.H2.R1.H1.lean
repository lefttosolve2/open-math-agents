import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1_H2_R1
import Mathlib

-- Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Affine `0, 1`-Normalization and Greedy `3`-AP Supersaturation in `ZMod p`

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1_H2_R1.H1` by:
1. Applying an affine map `x ↦ (b - a)⁻¹ * (x - a)` (`a ≠ b ∈ E`) to map `E` to a `4`-AP-free
   set `E'` of equal cardinality containing `0` and `1`;
2. Showing by shift averaging that any `G ⊆ ZMod p` with `p * r 3 N < N * G.card` (`3 * N < p`)
   contains a nontrivial `3`-AP `(u, v)` (`v ≠ 0`);
3. Greedy element deletion on `E'` to obtain `E'.card ≤ t + |T₃(E')|` with `t = p * r 3 N / N`.
-/

namespace OMA.R_Erdos142_R6_H2_R1_H2_R1_H1Helper

open Erdos142 Finset
open scoped Classical

lemma card_le_r_three {N : ℕ} {S : Finset ℕ} (hSI : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 3) : S.card ≤ Erdos142.r 3 N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨A, hAI, _, rfl⟩
    have hle := Finset.card_le_card hAI
    rw [Nat.card_Icc] at hle
    omega
  · exact ⟨S, hSI, hfree, rfl⟩

lemma exists_ap3_of_dense_zmod {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) (hNp : 3 * N < p)
    {G : Finset (ZMod p)} (hdense : p * Erdos142.r 3 N < N * G.card) :
    ∃ u v : ZMod p, v ≠ 0 ∧ u ∈ G ∧ u + v ∈ G ∧ u + 2 * v ∈ G := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : ZMod p → Finset ℕ := fun x => (Finset.Icc 1 N).filter (fun j => x + (j : ZMod p) ∈ G)
  have hsum : ∑ x : ZMod p, (S x).card = N * G.card := by
    simp_rw [S, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 N,
        ∑ x : ZMod p, (if x + (j : ZMod p) ∈ G then 1 else 0) = G.card := by
      intro j _
      rw [← Finset.card_filter]
      have hbij : (univ.filter fun x : ZMod p => x + (j : ZMod p) ∈ G) =
          G.image (fun z => z - (j : ZMod p)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; exact ⟨x + (j : ZMod p), h, by ring⟩
        · rintro ⟨z, hz, rfl⟩; simpa [sub_add_cancel] using hz
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by linear_combination h)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    have : N + 1 - 1 = N := by omega
    rw [this]
  have hex : ∃ x : ZMod p, Erdos142.r 3 N < (S x).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ x : ZMod p, (S x).card ≤ ∑ _x : ZMod p, Erdos142.r 3 N :=
      Finset.sum_le_sum fun x _ => hall x
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card] at hle
    omega
  obtain ⟨x, hx⟩ := hex
  have hnotfree : ¬ (S x : Set ℕ).IsAPOfLengthFree 3 := fun hfree => by
    have hle := card_le_r_three (Finset.filter_subset _ _) hfree
    dsimp only [S] at hx
    omega
  unfold Set.IsAPOfLengthFree at hnotfree
  push Not at hnotfree
  obtain ⟨T, hTsub, ⟨a, s, hTcard, hTeq⟩, _⟩ := hnotfree
  have hmem : ∀ i : ℕ, i < 3 → a + i * s ∈ S x := by
    intro i hi
    have hTi : a + i * s ∈ T := by
      rw [hTeq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
    exact Finset.mem_coe.mp (hTsub hTi)
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    have hsub1 : T ⊆ ({a} : Set ℕ) := by
      intro z hz
      rw [hTeq] at hz
      obtain ⟨i, _, rfl⟩ := hz
      simp [hs_eq]
    have hcard_le : ENat.card T ≤ ENat.card ({a} : Set ℕ) :=
      ENat.card_le_card_of_injective (Set.inclusion_injective hsub1)
    rw [hTcard, ENat.card_coe_set_eq, Set.encard_singleton] at hcard_le
    exact absurd hcard_le (by decide)
  have ha0 := (Finset.mem_filter.mp (hmem 0 (by decide)))
  have ha1 := (Finset.mem_filter.mp (hmem 1 (by decide)))
  have ha2 := (Finset.mem_filter.mp (hmem 2 (by decide)))
  have ha_ge : 1 ≤ a := by simpa using (Finset.mem_Icc.mp ha0.1).1
  have ha1_le : a + s ≤ N := by simpa using (Finset.mem_Icc.mp ha1.1).2
  have hs_lt_p : s < p := by omega
  have hs_ne : (s : ZMod p) ≠ 0 := by
    intro hz
    have hle := Nat.le_of_dvd hs_pos ((ZMod.natCast_eq_zero_iff s p).mp hz)
    omega
  refine ⟨x + (a : ZMod p), (s : ZMod p), hs_ne, ?_, ?_, ?_⟩
  · simpa using ha0.2
  · have h1 : x + (a : ZMod p) + (s : ZMod p) = x + ((a + 1 * s : ℕ) : ZMod p) := by
      push_cast; ring
    rw [h1]
    exact ha1.2
  · have h2 : x + (a : ZMod p) + 2 * (s : ZMod p) = x + ((a + 2 * s : ℕ) : ZMod p) := by
      push_cast; ring
    rw [h2]
    exact ha2.2

lemma greedy_ap3_count {p : ℕ} (hp : p.Prime) (t : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ n : ℕ, ∀ F : Finset (ZMod p), F.card = n →
      (∀ G ⊆ F, t < G.card → ∃ u v : ZMod p, v ≠ 0 ∧ u ∈ G ∧ u + v ∈ G ∧ u + 2 * v ∈ G) →
      F.card ≤ t + (univ.filter fun q : ZMod p × ZMod p =>
        q.2 ≠ 0 ∧ q.1 ∈ F ∧ q.1 + q.2 ∈ F ∧ q.1 + 2 * q.2 ∈ F).card := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro n
  induction n with
  | zero =>
    intro F hF _
    omega
  | succ m ih =>
    intro F hF hdense
    by_cases hle : F.card ≤ t
    · omega
    · have hgt : t < F.card := by omega
      obtain ⟨u, v, hv, hu, huv, hu2v⟩ := hdense F (Finset.Subset.refl F) hgt
      let F' := F.erase u
      have hF'card : F'.card = m := by
        dsimp only [F']
        rw [Finset.card_erase_of_mem hu]
        omega
      have hih := ih F' hF'card (fun G hG => hdense G (hG.trans (Finset.erase_subset u F)))
      let T := univ.filter fun q : ZMod p × ZMod p =>
        q.2 ≠ 0 ∧ q.1 ∈ F ∧ q.1 + q.2 ∈ F ∧ q.1 + 2 * q.2 ∈ F
      let T' := univ.filter fun q : ZMod p × ZMod p =>
        q.2 ≠ 0 ∧ q.1 ∈ F' ∧ q.1 + q.2 ∈ F' ∧ q.1 + 2 * q.2 ∈ F'
      have hss : T' ⊂ T := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, huv, hu2v⟩, ?_⟩
          intro hmem
          have hu' : u ∈ F' := (Finset.mem_filter.mp hmem).2.2.1
          exact (Finset.mem_erase.mp hu').1 rfl
        · intro q hq
          obtain ⟨_, hq2, h1, h2, h3⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2,
            Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, Finset.mem_of_mem_erase h3⟩
      have hcard_lt : T'.card < T.card := Finset.card_lt_card hss
      change F'.card ≤ t + T'.card at hih
      change F.card ≤ t + T.card
      omega

theorem affine_canon_and_ap3_rich :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1_H2_R1.H1 := by
  intro p N hp hN hNp E hE2 hEfree hrich
  have : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let φ : ZMod p → ZMod p := fun x => (b - a)⁻¹ * (x - a)
  have hφ_inj : Function.Injective φ := by
    intro x y h
    have hmul := congrArg (fun z : ZMod p => (b - a) * z) h
    dsimp only [φ] at hmul
    simp only [← mul_assoc, mul_inv_cancel₀ hba_ne, one_mul] at hmul
    linear_combination hmul
  let E' : Finset (ZMod p) := E.image φ
  have hE'card : E'.card = E.card := Finset.card_image_of_injective E hφ_inj
  have h0mem : (0 : ZMod p) ∈ E' :=
    Finset.mem_image.mpr ⟨a, ha, by simp [φ]⟩
  have h1mem : (1 : ZMod p) ∈ E' :=
    Finset.mem_image.mpr ⟨b, hb, by simp [φ, inv_mul_cancel₀ hba_ne]⟩
  have hE'free : ∀ u d : ZMod p, d ≠ 0 → ∃ j : Fin 4, u + (j.val : ZMod p) * d ∉ E' := by
    intro u d hd
    obtain ⟨j, hj⟩ := hEfree (a + (b - a) * u) ((b - a) * d) (mul_ne_zero hba_ne hd)
    refine ⟨j, fun hmem => hj ?_⟩
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
    dsimp only [φ] at hxeq
    have hmul := congrArg (fun z : ZMod p => (b - a) * z) hxeq
    rw [← mul_assoc, mul_inv_cancel₀ hba_ne, one_mul] at hmul
    have hx_eq : a + (b - a) * u + (j.val : ZMod p) * ((b - a) * d) = x := by
      linear_combination -hmul
    rw [hx_eq]
    exact hx
  let t : ℕ := p * Erdos142.r 3 N / N
  have hgreedy := greedy_ap3_count hp t E'.card E' rfl (fun G _ hGt => by
    have hdense : p * Erdos142.r 3 N < N * G.card := by
      have hdiv := Nat.div_add_mod (p * Erdos142.r 3 N) N
      have hmod := Nat.mod_lt (p * Erdos142.r 3 N) (by omega : 0 < N)
      have ht1 : t + 1 ≤ G.card := by omega
      have hmul : N * (t + 1) ≤ N * G.card := Nat.mul_le_mul_left N ht1
      dsimp only [t] at hmul
      nlinarith
    exact exists_ap3_of_dense_zmod hp hN hNp hdense)
  have h2t_lt : 2 * t < E'.card := by
    have hmul : N * (2 * t) ≤ 2 * p * Erdos142.r 3 N := by
      have h1 : N * t ≤ p * Erdos142.r 3 N := Nat.mul_div_le (p * Erdos142.r 3 N) N
      nlinarith
    have h2 : N * (2 * t) < N * E'.card := by rw [hE'card]; omega
    exact Nat.lt_of_mul_lt_mul_left h2
  refine ⟨E', hE'card, h0mem, h1mem, hE'free, ?_⟩
  omega

end OMA.R_Erdos142_R6_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos142_R6_H2_R1_H2_R1_H1Helper.affine_canon_and_ap3_rich
