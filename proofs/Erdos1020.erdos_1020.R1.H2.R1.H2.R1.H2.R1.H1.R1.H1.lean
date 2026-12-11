import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1 (case_two)

/-!
Pure-kernel proof of `(r = 4, k = 3)` (`OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1`):
establishes `Erdos1020.f 10 3 3 = 64` and `Erdos1020.f 13 4 3 = 385` via Katona's shadow theorem
and Lemma B4, then propagates to all `n ≥ 13` via `support_step`.
-/

/-

For each uniformity and matching size it suffices to check the two consecutive
ground-set sizes at which the two construction sizes exchange order. Below the
transition, extend the ground set. Above it, use the shifted-family link induction.
The lower-rank star already dominates at the higher-rank starting point by Pascal's rule.

Averaging over partitions settles n = r * k. Convexity of the binomial
coefficients bounds the first star point by r * k + (k - 1) / 2, so for
matching sizes three and four only the star point can remain.

The shifting, transport, graph and link arguments are from the repository's
Erdos1020.erdos_1020.R1.H2.R1.H1.R1 reduction. The lower constructions are due to
-/

namespace R2SupportW3.Shifting

open Finset UV FinsetFamily

section General

variable {α : Type*} [DecidableEq α]

theorem swap_map_of_mem_notMem (i j : α) (B : Finset α) (hi : i ∈ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {j}) \ {i} := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, mem_sdiff, mem_union, mem_singleton]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hj]
  · subst h2; simp [hi, Ne.symm hij]
  · simp [h1, h2]

theorem swap_map_of_notMem_mem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∈ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {i}) \ {j} := by
  rw [Equiv.swap_comm]
  exact swap_map_of_mem_notMem j i B hj hi

theorem swap_map_of_notMem_notMem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = B := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hi, hj]
  · subst h2; simp [hi, hj]
  · rfl

theorem matching_image (M : Finset (Finset α)) (hMd : (M : Set (Finset α)).Pairwise Disjoint)
    (τ : Equiv.Perm α) :
    ((M.image (fun B => B.map τ.toEmbedding) : Finset (Finset α)) : Set (Finset α)).Pairwise
      Disjoint := by
  rw [coe_image]
  rintro x ⟨B, hB, rfl⟩ y ⟨C, hC, rfl⟩ hxy
  rw [disjoint_map]
  exact hMd hB hC (fun h => hxy (by rw [h]))

/-- The (i, j)-shift does not create a k-matching. -/
theorem nomatch_compression (i j : α) (_hij : i ≠ j) (F : Finset (Finset α)) (k : ℕ)
    (hF : ¬ F.HasHypergraphMatching k) : ¬ (𝓒 {i} {j} F).HasHypergraphMatching k := by
  rintro ⟨M, hMC, hMc, hMd⟩
  by_cases hN : ∀ B ∈ M, B ∈ F
  · exact hF ⟨M, hN, hMc, hMd⟩
  push Not at hN
  obtain ⟨B0, hB0M, hB0F⟩ := hN
  have hB0C := hMC hB0M
  have hiB0 : i ∈ B0 := singleton_subset_iff.mp (le_of_mem_compression_of_notMem hB0C hB0F)
  have hjB0 : j ∉ B0 := disjoint_singleton_left.mp (disjoint_of_mem_compression_of_notMem hB0C hB0F)
  set τ := Equiv.swap i j
  have hτ : ∀ B ∈ M, B.map τ.toEmbedding ∈ F := by
    intro B hB
    by_cases hBB0 : B = B0
    · subst hBB0
      rw [swap_map_of_mem_notMem i j B hiB0 hjB0]
      have := sup_sdiff_mem_of_mem_compression_of_notMem hB0C hB0F
      simpa using this
    have hdis : Disjoint B B0 := hMd hB hB0M hBB0
    have hiB : i ∉ B := fun h => disjoint_left.mp hdis h hiB0
    by_cases hjB : j ∈ B
    · rw [swap_map_of_notMem_mem i j B hiB hjB]
      have := sup_sdiff_mem_of_mem_compression (hMC hB) (singleton_subset_iff.mpr hjB)
        (disjoint_singleton_left.mpr hiB)
      simpa using this
    · rw [swap_map_of_notMem_notMem i j B hiB hjB]
      by_contra hBF
      exact hiB (singleton_subset_iff.mp (le_of_mem_compression_of_notMem (hMC hB) hBF))
  apply hF
  refine ⟨M.image (fun B => B.map τ.toEmbedding), ?_, ?_, matching_image M hMd τ⟩
  · intro x hx
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
    exact hτ B hB
  · rw [card_image_of_injective _ (map_injective τ.toEmbedding), hMc]

end General

section FinN

variable {n : ℕ}

/-- total weight of a family on Fin n -/
theorem weight_compress (i j : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) (hj : j ∈ A) :
    (∑ x ∈ (A ∪ {i}) \ {j}, (x : ℕ)) + (j : ℕ) = (∑ x ∈ A, (x : ℕ)) + (i : ℕ) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hset : (A ∪ {i}) \ {j} = insert i (A.erase j) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl h1
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inr h, h ▸ hij⟩
      · exact ⟨Or.inl h2, h1⟩
  rw [hset, sum_insert (fun h => hi (mem_of_mem_erase h))]
  have := sum_erase_add A (fun x : Fin n => (x : ℕ)) hj
  omega

theorem weight_lt (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
    (hne : 𝓒 {i} {j} F ≠ F) :
    ∑ A ∈ 𝓒 {i} {j} F, ∑ x ∈ A, (x : ℕ) < ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) := by
  set D := F.filter (fun a => compress {i} {j} a ∉ F) with hD
  set K := F.filter (fun a => compress {i} {j} a ∈ F) with hK
  have hC : 𝓒 {i} {j} F = K ∪ D.image (compress {i} {j}) := by
    rw [compression, filter_image]
  have hDne : D.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hDe
    apply hne
    rw [hC, hDe, image_empty, union_empty, hK]
    apply filter_true_of_mem
    intro a ha
    by_contra hca
    have : a ∈ D := mem_filter.mpr ⟨ha, hca⟩
    rw [hDe] at this
    simp at this
  have hdisj : Disjoint K (D.image (compress {i} {j})) := by
    rw [disjoint_left]
    intro a haK haD
    obtain ⟨b, hb, rfl⟩ := mem_image.mp haD
    exact (mem_filter.mp hb).2 (mem_filter.mp haK).1
  have hinj : Set.InjOn (compress {i} {j}) (D : Set (Finset (Fin n))) := compress_injOn
  rw [hC, sum_union hdisj, sum_image hinj]
  rw [← sum_filter_add_sum_filter_not F (fun a => compress {i} {j} a ∈ F)]
  apply Nat.add_lt_add_left
  apply sum_lt_sum_of_nonempty hDne
  intro A hA
  have hAF := (mem_filter.mp hA).1
  have hcA := (mem_filter.mp hA).2
  unfold compress at hcA ⊢
  split_ifs with h
  · have hiA : i ∉ A := disjoint_singleton_left.mp h.1
    have hjA : j ∈ A := singleton_subset_iff.mp h.2
    have := weight_compress i j A hiA hjA
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [sup_eq_union] at this ⊢
    omega
  · rw [if_neg h] at hcA
    exact absurd hAF hcA

theorem exists_shifted_aux (r k : ℕ) : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)),
    ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) = w → (∀ e ∈ F, e.card = r) → ¬ F.HasHypergraphMatching k →
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro F hw hF hM
    by_cases hs : ∀ i j : Fin n, i < j → 𝓒 {i} {j} F = F
    · exact ⟨F, rfl, hF, hM, hs⟩
    push Not at hs
    obtain ⟨i, j, hij, hne⟩ := hs
    have hlt := weight_lt i j hij F hne
    have hF' : ∀ e ∈ 𝓒 {i} {j} F, e.card = r := by
      have hsz : (F : Set (Finset (Fin n))).Sized r := fun e he => hF e he
      have := hsz.uvCompression (u := {i}) (v := {j}) (by simp)
      exact fun e he => this he
    obtain ⟨G, hGc, hG⟩ := ih _ (hw ▸ hlt) (𝓒 {i} {j} F) rfl hF'
      (nomatch_compression i j (ne_of_lt hij) F k hM)
    exact ⟨G, by rw [hGc, card_compression], hG⟩

/-- Every r-uniform family on Fin n with no k-matching has a shifted counterpart of the same
size, still r-uniform and with no k-matching. -/
theorem exists_shifted (r k : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G :=
  exists_shifted_aux r k _ F rfl hF hM

/-- In a shifted family, replacing an element by a smaller absent one stays in the family. -/
theorem shifted_mem (G : Finset (Finset (Fin n)))
    (hG : ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G) (A : Finset (Fin n)) (hA : A ∈ G)
    (i j : Fin n) (hij : i < j) (hi : i ∉ A) (hj : j ∈ A) : (A ∪ {i}) \ {j} ∈ G := by
  have hA' : A ∈ 𝓒 {i} {j} G := by rw [hG i j hij]; exact hA
  have := sup_sdiff_mem_of_mem_compression hA' (singleton_subset_iff.mpr hj)
    (disjoint_singleton_left.mpr hi)
  simpa using this

end FinN

end R2SupportW3.Shifting

namespace R2SupportW3.Shifting

open Finset UV FinsetFamily

section Induct

variable {n : ℕ}

theorem card_lt (m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]
  omega

theorem card_Ico (a b : ℕ) (hab : a ≤ b) (h : b ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b)).card = b - a := by
  have h1 : (univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b) =
      (univ.filter (fun x : Fin n => (x : ℕ) < b)) \ (univ.filter (fun x : Fin n => (x : ℕ) < a)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
    tauto
  have h2 : (univ.filter (fun x : Fin n => (x : ℕ) < a)) ⊆ (univ.filter (fun x : Fin n => (x : ℕ) < b)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  rw [h1, card_sdiff_of_subset h2, card_lt b h, card_lt a (by omega)]

theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

theorem choose2_odd (d : ℕ) : (2 * d + 1).choose 2 = d * (2 * d + 1) := by
  rw [Nat.choose_two_right, show 2 * d + 1 - 1 = 2 * d by omega]
  rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring]
  omega

/-- pairs within [m] meeting [t] -/
theorem count_meet (m t : ℕ) (htm : t ≤ m) (hmn : m ≤ n) :
    ((((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).powersetCard 2).filter
      (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)).card + (m - t).choose 2 ≤ m.choose 2 := by
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set Q := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < m)
  have hQ : Q.card = m - t := card_Ico t m htm hmn
  have hQR : Q ⊆ Rm := by
    intro x hx
    simp only [Q, Rm, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2
  have hdis : Disjoint ((Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t))
      (Q.powersetCard 2) := by
    rw [disjoint_left]
    intro e he he2
    obtain ⟨-, x, hx, hxt⟩ := mem_filter.mp he
    have := (mem_powersetCard.mp he2).1 hx
    simp only [Q, mem_filter, mem_univ, true_and] at this
    omega
  have hU := card_le_card (union_subset
    (filter_subset (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t) (Rm.powersetCard 2))
    (powersetCard_mono hQR (n := 2)))
  rw [card_union_of_disjoint hdis, card_powersetCard, card_powersetCard, hQ,
    card_lt m hmn] at hU
  exact hU

/-- Erdős–Gallai for shifted graphs inside [m], in the star regime. -/
theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m)
    (hsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (m - s).choose 2 ≤ m.choose 2 := by
  -- some pattern pair {t, 2s+1-t} is missing
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin n)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt
      have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin n) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have htn : t < n := by omega
  have hqn : 2 * s + 1 - t < n := by omega
  -- every edge meets [t] or lies in [t, 2s+1-t)
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, y, hy, hyc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he).1
    -- order the pair
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hy)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hyc (hnot y (by simp)); omega
      · exact hyc (hnot y (by simp))
    set p : Fin n := ⟨t, htn⟩
    set q : Fin n := ⟨2 * s + 1 - t, hqn⟩
    -- step 1: move a down to t
    have h1 : ({p, b} : Finset (Fin n)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap
        rw [← this]; exact he
      · have hpa : p < a := by
          show (t : ℕ) < a
          omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    -- step 2: move b down to 2s+1-t
    have h2 : ({p, q} : Finset (Fin n)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'
        rw [← this]; exact h1
      · have hqb : q < b := by
          show 2 * s + 1 - t < (b : ℕ)
          omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss htn hqn h2
  -- count
  have hX := count_meet m t (by omega) hmn
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set X := (Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (hL e he).1⟩, h⟩
      intro x hx
      simp only [Rm, mem_filter, mem_univ, true_and]
      exact (hL e he).2 x hx
    · right
      rw [mem_powersetCard]
      refine ⟨?_, (hL e he).1⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, choose2_odd] at hcardL
  have hstep := choose2_step (m - s) (2 * (s - t) + 1) (by omega) (s - t)
  rw [show m - s + (s - t) = m - t by omega] at hstep
  have e1 : (s - t) * (2 * (s - t) + 1) = (s - t) * (2 * (s - t) + 1) := rfl
  generalize (s - t) * (2 * (s - t) + 1) = P at hcardL hstep
  omega

end Induct

end R2SupportW3.Shifting

namespace R2SupportW3.Shifting

open Finset UV FinsetFamily

section Gen

variable {n : ℕ}

theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
    (e.preimage (Fin.castLEEmb hmn) (Fin.castLEEmb hmn).injective.injOn).map
      (Fin.castLEEmb hmn) = e := by
  ext x
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, he x hx⟩, ?_, ?_⟩
    · have : Fin.castLEEmb hmn ⟨x, he x hx⟩ = x := Fin.ext rfl
      rw [this]; exact hx
    · exact Fin.ext rfl

/-- A family on Fin n supported on [m] is counted by f m. -/
theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
    (hG : ∀ e ∈ G, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) (hM : ¬ G.HasHypergraphMatching k) :
    G.card ≤ Erdos1020.f m r k := by
  classical
  set emb := Fin.castLEEmb hmn
  let pre : Finset (Fin n) → Finset (Fin m) := fun e => e.preimage emb emb.injective.injOn
  have hpre : ∀ e ∈ G, (pre e).map emb = e := fun e he => map_preimage_eq m hmn e (hG e he).2
  set G' := G.image pre
  have hinj : Set.InjOn pre (G : Set (Finset (Fin n))) := by
    intro a ha b hb hab
    rw [← hpre a ha, ← hpre b hb]
    simp only [pre] at hab ⊢
    rw [hab]
  have hcard : G'.card = G.card := card_image_of_injOn hinj
  have hG'r : ∀ e' ∈ G', e'.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [← card_map emb, hpre e he]
    exact (hG e he).1
  have hM' : ¬ G'.HasHypergraphMatching k := by
    rintro ⟨M', hM'G, hM'c, hM'd⟩
    apply hM
    refine ⟨M'.image (fun e' => e'.map emb), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e', he', rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hM'G he')
      rw [hpre e he]; exact he
    · rw [card_image_of_injective _ (map_injective emb), hM'c]
    · rw [coe_image]
      rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hxy
      rw [disjoint_map]
      exact hM'd ha hb (fun h => hxy (by rw [h]))
  rw [← hcard]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin m)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  refine ⟨?_, hM'⟩
  rw [mem_powerset]
  intro e he
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hG'r e he⟩

/-- the link of the top vertex v = m of a shifted family has no k-matching once 3k ≤ m -/
theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) (hM : ¬ G.HasHypergraphMatching k)
    (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert (⟨m, hmn⟩ : Fin n) e ∈ G) :
    ¬ L.HasHypergraphMatching k := by
  classical
  rintro ⟨M, hML, hMc, hMd⟩
  set v : Fin n := ⟨m, hmn⟩ with hv
  set U := M.biUnion id with hUdef
  have hU : U.card ≤ r * k := by
    calc U.card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
      _ = ∑ _e ∈ M, r := sum_congr rfl (fun e he => (hL e (hML he)).1)
      _ = r * k := by rw [sum_const, smul_eq_mul, hMc, mul_comm]
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  have hAv : k ≤ (Rm \ U).card := by
    have h1 := le_card_sdiff U Rm
    rw [card_lt m hmn.le] at h1
    have : (r + 1) * k = r * k + k := by ring
    generalize r * k = P at hU hm this
    omega
  obtain ⟨C, hCA, hCc⟩ := exists_subset_card_eq hAv
  have hcardeq : Fintype.card {x // x ∈ M} = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hMc, hCc]
  let g : {x // x ∈ M} ≃ {x // x ∈ C} := Fintype.equivOfCardEq hcardeq
  have hgC : ∀ e : {x // x ∈ M}, (g e).1 ∈ Rm ∧ (g e).1 ∉ U := by
    intro e
    have := hCA (g e).2
    exact mem_sdiff.mp this
  have hgnot : ∀ e e' : {x // x ∈ M}, (g e).1 ∉ e'.1 := by
    intro e e' hc
    exact (hgC e).2 (mem_biUnion.mpr ⟨e'.1, e'.2, hc⟩)
  let φ : {x // x ∈ M} → Finset (Fin n) := fun e => insert (g e).1 e.1
  have hφd : ∀ e1 e2 : {x // x ∈ M}, e1 ≠ e2 → Disjoint (φ e1) (φ e2) := by
    intro e1 e2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [φ, mem_insert] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact hne (g.injective (Subtype.ext (h1.symm.trans h2)))
    · exact hgnot e1 e2 (h1 ▸ h2)
    · exact hgnot e2 e1 (h2 ▸ h1)
    · exact disjoint_left.mp (hMd e1.2 e2.2 (fun h => hne (Subtype.ext h))) h1 h2
  have hφinj : Function.Injective φ := by
    intro e1 e2 h
    by_contra hne
    have hd := hφd e1 e2 hne
    rw [h, disjoint_self_iff_empty] at hd
    have : (g e2).1 ∈ φ e2 := mem_insert_self _ _
    rw [hd] at this
    simp at this
  have hφG : ∀ e : {x // x ∈ M}, φ e ∈ G := by
    intro e
    obtain ⟨-, hlt, hins⟩ := hL e.1 (hML e.2)
    set c := (g e).1
    have hcm : (c : ℕ) < m := by
      have := (hgC e).1
      simp only [Rm, mem_filter, mem_univ, true_and] at this
      exact this
    have hcv : c < v := by
      show (c : ℕ) < m
      exact hcm
    have hvnot : v ∉ e.1 := by
      intro hve
      have := hlt v hve
      simp [hv] at this
    have hcnot : c ∉ insert v e.1 := by
      rw [mem_insert, not_or]
      exact ⟨ne_of_lt hcv, hgnot e e⟩
    have := hG (insert v e.1) hins c v hcv hcnot (mem_insert_self _ _)
    convert this using 1
    ext x
    simp only [φ, mem_insert, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inr h, ?_⟩
        rw [h]; exact ne_of_lt hcv
      · refine ⟨Or.inl (Or.inr h), ?_⟩
        rintro rfl; exact hvnot h
    · rintro ⟨(h | h) | h, hx⟩
      · exact absurd h hx
      · exact Or.inr h
      · exact Or.inl h
  apply hM
  refine ⟨M.attach.image φ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, rfl⟩ := mem_image.mp hx
    exact hφG e
  · rw [card_image_of_injective _ hφinj, card_attach, hMc]
  · rw [coe_image]
    rintro x ⟨a, -, rfl⟩ y ⟨b, -, rfl⟩ hxy
    exact hφd a b (fun h => hxy (by rw [h]))

theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1))
    (G : Finset (Finset (Fin n))) (hG3 : ∀ e ∈ G, e.card = r + 1)
    (hGM : ¬ G.HasHypergraphMatching k)
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) :
    ∀ m, m0 ≤ m → m ≤ n →
      (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m)).card +
        (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hmn
    have := transport m0 (r + 1) k hmn (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m0))
      (fun e he => ⟨hG3 e (filter_subset _ _ he), (mem_filter.mp he).2⟩)
      (fun ⟨M, hMG, hMc, hMd⟩ => hGM ⟨M, hMG.trans (filter_subset _ _), hMc, hMd⟩)
    omega
  | succ m hm ih =>
    intro hmn
    have ih := ih (by omega)
    have hmlt : m < n := by omega
    set v : Fin n := ⟨m, hmlt⟩ with hv
    set Fm := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m) with hFm
    set Fm1 := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m + 1) with hFm1
    set Top := Fm1.filter (fun A => v ∈ A) with hTop
    have hrest : Fm1.filter (fun A => ¬ v ∈ A) = Fm := by
      ext A
      simp only [hFm, hFm1, mem_filter]
      constructor
      · rintro ⟨⟨hAG, hA⟩, hvA⟩
        refine ⟨hAG, fun x hx => ?_⟩
        have h1 := hA x hx
        have h2 : x ≠ v := fun h => hvA (h ▸ hx)
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rintro ⟨hAG, hA⟩
        refine ⟨⟨hAG, fun x hx => by have := hA x hx; omega⟩, fun hvA => ?_⟩
        have := hA v hvA
        simp [hv] at this
    have hsplit : Top.card + Fm.card = Fm1.card := by
      rw [← hrest]
      exact card_filter_add_card_filter_not _
    set L := Top.image (fun A => A.erase v) with hLdef
    have hLc : L.card = Top.card := by
      apply card_image_of_injOn
      intro A hA B hB h
      have hvA := (mem_filter.mp hA).2
      have hvB := (mem_filter.mp hB).2
      simp only at h
      rw [← insert_erase hvA, ← insert_erase hvB, h]
    have hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert v e ∈ G := by
      intro e he
      obtain ⟨A, hA, rfl⟩ := mem_image.mp he
      have hvA := (mem_filter.mp hA).2
      have hA1 := (mem_filter.mp hA).1
      have hAG := (mem_filter.mp hA1).1
      have hAlt := (mem_filter.mp hA1).2
      refine ⟨?_, ?_, ?_⟩
      · rw [card_erase_of_mem hvA, hG3 A hAG, Nat.add_sub_cancel]
      · intro x hx
        have h1 := hAlt x (mem_of_mem_erase hx)
        have h2 : x ≠ v := ne_of_mem_erase hx
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rw [insert_erase hvA]; exact hAG
    have hLnm := link_nomatch m k r (by omega) hmlt G hG hGM L hL
    have hLsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L := by
      intro e he i j hij hie hje
      obtain ⟨he2, hlt, hins⟩ := hL e he
      have hjm : (j : ℕ) < m := hlt j hje
      have hiv : i ≠ v := by
        intro h
        have : (i : ℕ) = m := by rw [h]
        have : (i : ℕ) < j := hij
        omega
      have hjv : j ≠ v := by
        intro h
        have : (j : ℕ) = m := by rw [h]
        omega
      have hvnot : v ∉ e := by
        intro hve
        have := hlt v hve
        simp [hv] at this
      have hA' := hG (insert v e) hins i j hij
        (by rw [mem_insert, not_or]; exact ⟨hiv, hie⟩) (mem_insert_of_mem hje)
      rw [hLdef, mem_image]
      refine ⟨(insert v e ∪ {i}) \ {j}, ?_, ?_⟩
      · rw [hTop, mem_filter, hFm1, mem_filter]
        refine ⟨⟨hA', ?_⟩, ?_⟩
        · intro x hx
          simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hx
          rcases hx.1 with (h | h) | h
          · rw [h]; simp [hv]
          · have := hlt x h; omega
          · rw [h]; have : (i : ℕ) < j := hij; omega
        · simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
          refine ⟨by simp, ?_⟩
          intro h
          exact hjv h.symm
      · ext x
        simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxv, (h | h) | h, hxj⟩
          · exact absurd h hxv
          · exact ⟨Or.inl h, hxj⟩
          · exact ⟨Or.inr h, hxj⟩
        · rintro ⟨h | h, hxj⟩
          · exact ⟨fun hx => hvnot (hx ▸ h), Or.inl (Or.inr h), hxj⟩
          · exact ⟨fun hx => hiv (h ▸ hx), Or.inr h, hxj⟩
    have hEG := hprev m (by omega) (by omega) L
      (fun e he => ⟨(hL e he).1, (hL e he).2.1⟩) hLsh hLnm
    have p1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ' m r
    have hkr : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have p2 : (m + 1 - (k - 1)).choose (r + 1) =
        (m - (k - 1)).choose r + (m - (k - 1)).choose (r + 1) := by
      rw [show m + 1 - (k - 1) = (m - (k - 1)) + 1 by omega]
      exact Nat.choose_succ_succ' _ r
    omega

theorem f_le_forall (n r k B : ℕ)
    (h : ∀ H : Finset (Finset (Fin n)), H ⊆ (univ : Finset (Fin n)).powersetCard r →
      ¬ H.HasHypergraphMatching k → H.card ≤ B) : Erdos1020.f n r k ≤ B := by
  classical
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))] at hH
  exact h H (mem_powerset.mp hH.1) hH.2

/-- support form of the step: the claim for r on [a, n] and the base at m0 give the claim for r+1 -/
theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1)) :
    ∀ m, m0 ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r + 1 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm hmn L hL hLsh hLM
  have := trace_step k r hk a m0 ham hm0 hprev hbase L (fun e he => (hL e he).1) hLM hLsh m hm hmn
  rwa [filter_true_of_mem (fun A hA => (hL A hA).2)] at this

/-- the graph case, unconditionally -/
theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

theorem f_of_support (r k : ℕ) (n : ℕ)
    (hS : ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < n) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (n - (k - 1)).choose r ≤ n.choose r) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Erdos1020.f n r k ≤ n.choose r - (n - k + 1).choose r := by
  apply f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    exists_shifted r k H (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  have key := hS G (fun e he => ⟨hG3 e he, fun x _ => x.isLt⟩)
    (fun A hA i j hij hi hj => shifted_mem G hGs A hA i j hij hi hj) hGM
  rw [hGc, show n - (k - 1) = n - k + 1 by omega] at key
  omega

end Gen

end R2SupportW3.Shifting

namespace R2SupportW3

open Finset Erdos1020

theorem le_f {n r k : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ H.HasHypergraphMatching k) : H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr hH, hM⟩

theorem part2 (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  classical
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := k - 1) (by simp; omega)
  have hsub : (Tᶜ).powersetCard r ⊆ (univ : Finset (Fin n)).powersetCard r :=
    powersetCard_mono (subset_univ _)
  have h := le_f (k := k) ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)
    sdiff_subset ?_
  · rw [card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard, card_univ,
      Fintype.card_fin, card_compl, Fintype.card_fin, hT] at h
    have e : n - (k - 1) = n - k + 1 := by omega
    rwa [e] at h
  · rintro ⟨M, hMH, hMc, hMd⟩
    have hsub2 : M.biUnion (fun e => e ∩ T) ⊆ T := by
      intro x hx
      obtain ⟨e, -, hxe⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxe).2
    have hcard : (M.biUnion (fun e => e ∩ T)).card = ∑ e ∈ M, (e ∩ T).card :=
      card_biUnion (fun x hx y hy hxy =>
        (hMd hx hy hxy).mono inter_subset_left inter_subset_left)
    have hge : ∀ e ∈ M, 1 ≤ (e ∩ T).card := by
      intro e he
      have h1 := hMH he
      rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at h1
      have hne : ¬ e ⊆ Tᶜ := fun hs => h1.2 ⟨hs, h1.1.2⟩
      obtain ⟨x, hxe, hxT⟩ := not_subset.mp hne
      have hx : x ∈ T := by simpa using hxT
      exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩
    have hsum : k ≤ ∑ e ∈ M, (e ∩ T).card := by
      calc k = ∑ e ∈ M, 1 := by simp [hMc]
        _ ≤ _ := sum_le_sum hge
    have h3 := card_le_card hsub2
    rw [hcard, hT] at h3
    omega

/- The permutation-counting and disjoint-block lemmas below are adapted from . -/
end R2SupportW3

/-
# Identity (I2) for the first star point at matching number two

Let `r ≥ 2`, `n = 3*r + 1`, `F` an `r`-uniform family on `Fin n` with no 3-matching,
and `a ≠ b : Fin n`. Put `Y = univ \ {a, b}`, `C = (2*r - 1).choose (r - 1)`,
and `Star = (3*r + 1).choose r - (3*r - 1).choose r`.

This module formalizes:
* Regular disjointness-graph neighborhood bound (`disj_neighbors_card_ge`),
* Nonnegativity of `ε'(E)` (`epsPrime_nonneg`),
* Exact complementary-pair identity for holes (`compl_pair_exact`),
* Exact `ℕ` and `ℤ` forms of Fable's Identity (I2) (`identity_I2_nat`, `identity_I2_int`).
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- Three pairwise disjoint nonempty members form a matching of size 3. -/
theorem no_three {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (free : ¬ F.HasHypergraphMatching 3) {X₁ X₂ X₃ : Finset α}
    (h₁ : X₁ ∈ F) (h₂ : X₂ ∈ F) (h₃ : X₃ ∈ F)
    (n₁ : X₁.Nonempty) (n₂ : X₂.Nonempty)
    (d₁₂ : Disjoint X₁ X₂) (d₁₃ : Disjoint X₁ X₃) (d₂₃ : Disjoint X₂ X₃) : False := by
  apply free
  have e₁₂ : X₁ ≠ X₂ := Disjoint.ne (by simpa using n₁.ne_empty) d₁₂
  have e₁₃ : X₁ ≠ X₃ := Disjoint.ne (by simpa using n₁.ne_empty) d₁₃
  have e₂₃ : X₂ ≠ X₃ := Disjoint.ne (by simpa using n₂.ne_empty) d₂₃
  refine ⟨{X₁, X₂, X₃}, ?_, ?_, ?_⟩
  · intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [e₁₂, e₁₃]), card_pair e₂₃]
  · intro A hA B hB ne
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first
        | exact (ne rfl).elim
        | assumption
        | exact Disjoint.symm (by assumption)

/-- The central binomial coefficient is twice its upper-left neighbour. -/
theorem central_double (r : ℕ) (hr : 1 ≤ r) :
    (2 * r).choose r = 2 * (2 * r - 1).choose (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h3 : k + 1 - 1 = k := by omega
  rw [h2, h3, h1, Nat.choose_succ_succ, Nat.choose_symm_half]
  omega

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fixed_point_free_invol {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) :
    2 * (S.card / 2) = S.card := by
  suffices h : Even S.card by
    rcases h with ⟨k, hk⟩
    omega
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hempty : S = ∅
    · subst hempty; simp
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hempty
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (erase_subset _ _).trans (erase_subset _ _)
        · intro heq
          have : x ∈ S' := heq ▸ hx
          exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
      have hcard : S.card = S'.card + 2 := by
        have hfx_in : f x ∈ S.erase x := mem_erase.mpr ⟨hne_x, hfx⟩
        have h1 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := card_erase_add_one hfx_in
        omega
      have hS'sub : S' ⊆ S := hsub.subset
      have hS'even : Even S'.card := ih S' hsub
        (fun y hy => by
          have hyS : y ∈ S := hS'sub hy
          have h1 : y ≠ f x := (mem_erase.mp hy).1
          have h2 : y ≠ x := (mem_erase.mp (mem_erase.mp hy).2).1
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
          · intro hfy
            apply h2
            calc y = f (f y) := (hinv y hyS).symm
              _ = f (f x) := by rw [hfy]
              _ = x := hinv x hx
          · intro hfy
            apply h1
            calc y = f (f y) := (hinv y hyS).symm
              _ = f x := by rw [hfy])
        (fun y hy => hinv y (hS'sub hy))
        (fun y hy => hne y (hS'sub hy))
      rcases hS'even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- In the `r`-regular disjointness graph on `(r - 1)`-subsets of a `(2*r - 1)`-set `W`,
every subset `U` has at least `|U|` neighbours. -/
theorem disj_neighbors_card_ge {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (W : Finset α) (hW : W.card = 2 * r - 1)
    (U : Finset (Finset α)) (hU : U ⊆ W.powersetCard (r - 1)) :
    U.card ≤ ((W.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ U, Disjoint M M')).card := by
  classical
  set V := W.powersetCard (r - 1)
  set N := V.filter (fun M' => ∃ M ∈ U, Disjoint M M')
  have deg_eq (M : Finset α) (hM : M ∈ V) :
      ((W \ M).powersetCard (r - 1)).card = r := by
    obtain ⟨hMW, hMc⟩ := mem_powersetCard.mp hM
    rw [card_powersetCard, card_sdiff_of_subset hMW, hW, hMc]
    have hsub : 2 * r - 1 - (r - 1) = r := by omega
    rw [hsub, Nat.choose_symm hr, Nat.choose_one_right]
  have lower : r * U.card ≤ ∑ M ∈ U, (N.filter (Disjoint M ·)).card := by
    calc r * U.card = ∑ _M ∈ U, r := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ M ∈ U, (N.filter (Disjoint M ·)).card := by
        apply sum_le_sum
        intro M hM
        rw [← deg_eq M (hU hM)]
        apply card_le_card
        intro M' hM'
        obtain ⟨hM'sub, hM'c⟩ := mem_powersetCard.mp hM'
        obtain ⟨hM'W, hdis⟩ := subset_sdiff.mp hM'sub
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hM'W, hM'c⟩,
          ⟨M, hM, hdis.symm⟩⟩, hdis.symm⟩
  have swap : ∑ M ∈ U, (N.filter (Disjoint M ·)).card =
      ∑ M' ∈ N, (U.filter (fun M => Disjoint M M')).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have upper : ∑ M' ∈ N, (U.filter (fun M => Disjoint M M')).card ≤ r * N.card := by
    calc ∑ M' ∈ N, (U.filter (fun M => Disjoint M M')).card
        ≤ ∑ _M' ∈ N, r := by
          apply sum_le_sum
          intro M' hM'
          rw [← deg_eq M' (mem_filter.mp hM').1]
          apply card_le_card
          intro M hM
          obtain ⟨hMU, hdis⟩ := mem_filter.mp hM
          obtain ⟨hMW, hMc⟩ := mem_powersetCard.mp (hU hMU)
          exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hMW, hdis⟩, hMc⟩
      _ = r * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hmul : r * U.card ≤ r * N.card := lower.trans (swap.le.trans upper)
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Ordered pairs of disjoint members of `𝒜`. -/
def orderedDisjPairs {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    Finset (Finset α × Finset α) :=
  (𝒜 ×ˢ 𝒜).filter (fun p => Disjoint p.1 p.2)

/-- Number of ordered disjoint pairs in `𝒜`. -/
def dp2 {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) : ℕ :=
  (orderedDisjPairs 𝒜).card

/-- Number of unordered disjoint pairs in `𝒜`. -/
def dp {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) : ℕ :=
  ((𝒜.powersetCard 2).filter (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)).card

theorem dp2_eq_sum {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    dp2 𝒜 = ∑ E ∈ 𝒜, (𝒜.filter (Disjoint E ·)).card := by
  classical
  unfold dp2 orderedDisjPairs
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro E _
  rw [card_filter]

theorem dp2_eq_two_mul_dp {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α))
    (hne : ∀ E ∈ 𝒜, E.Nonempty) :
    dp2 𝒜 = 2 * dp 𝒜 := by
  classical
  set T := (𝒜.powersetCard 2).filter (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
  let g : Finset α × Finset α → Finset (Finset α) := fun p => {p.1, p.2}
  have hmaps : ∀ p ∈ orderedDisjPairs 𝒜, g p ∈ T := by
    intro p hp
    obtain ⟨hprod, hdis⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    have hne12 : p.1 ≠ p.2 := Disjoint.ne (by simpa using (hne p.1 h1).ne_empty) hdis
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne12⟩, ?_⟩
    · intro X hX
      simp only [g, mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    · intro A hA B hB hAB
      simp only [g, mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hAB rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hAB rfl).elim
  have hfib : ∀ P ∈ T, ((orderedDisjPairs 𝒜).filter (fun p => g p = P)).card = 2 := by
    intro P hP
    obtain ⟨hPsub, hPpw⟩ := mem_filter.mp hP
    obtain ⟨hP𝒜, hPc⟩ := mem_powersetCard.mp hPsub
    obtain ⟨E₁, E₂, hne12, rfl⟩ := card_eq_two.mp hPc
    have hE₁ : E₁ ∈ 𝒜 := hP𝒜 (by simp)
    have hE₂ : E₂ ∈ 𝒜 := hP𝒜 (by simp)
    have hdis : Disjoint E₁ E₂ := hPpw E₁ (by simp) E₂ (by simp) hne12
    have hset : (orderedDisjPairs 𝒜).filter (fun p => g p = {E₁, E₂}) = {(E₁, E₂), (E₂, E₁)} := by
      ext ⟨A, B⟩
      simp only [mem_filter, orderedDisjPairs, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
        g]
      constructor
      · rintro ⟨⟨⟨hA, hB⟩, hAB⟩, heq⟩
        have hneAB : A ≠ B := Disjoint.ne (by simpa using (hne A hA).ne_empty) hAB
        have hA' : A ∈ ({E₁, E₂} : Finset (Finset α)) := heq ▸ (by simp)
        have hB' : B ∈ ({E₁, E₂} : Finset (Finset α)) := heq ▸ (by simp)
        simp only [mem_insert, mem_singleton] at hA' hB'
        rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
        · exact (hneAB rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hneAB rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hE₁, hE₂⟩, hdis⟩, rfl⟩
        · exact ⟨⟨⟨hE₂, hE₁⟩, hdis.symm⟩, pair_comm _ _⟩
    rw [hset, card_pair (by intro h; exact hne12 (Prod.mk.inj h).1)]
  calc dp2 𝒜 = ∑ P ∈ T, ((orderedDisjPairs 𝒜).filter (fun p => g p = P)).card :=
        card_eq_sum_card_fiberwise hmaps
    _ = ∑ _P ∈ T, 2 := sum_congr rfl hfib
    _ = 2 * dp 𝒜 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

section IdentitySetup

variable {n : ℕ}

/-- The complement `Y = univ \ {a, b}` of the chosen pair `{a, b}`. -/
def YOf (a b : Fin n) : Finset (Fin n) := (univ : Finset (Fin n)) \ {a, b}

/-- Escapes: members of `F` avoiding `a` and `b`. -/
def escapes (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (· ⊆ YOf a b)

/-- Holes for `a`: `(r - 1)`-subsets `M ⊆ Y` with `insert a M ∉ F`. -/
def holesA (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  ((YOf a b).powersetCard (r - 1)).filter (fun M => insert a M ∉ F)

/-- Holes for `b`: `(r - 1)`-subsets `M ⊆ Y` with `insert b M ∉ F`. -/
def holesB (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  ((YOf a b).powersetCard (r - 1)).filter (fun M => insert b M ∉ F)

/-- Double holes for `{a, b}`: `(r - 2)`-subsets `Q ⊆ Y` with `insert a (insert b Q) ∉ F`. -/
def holesAB (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  ((YOf a b).powersetCard (r - 2)).filter (fun Q => insert a (insert b Q) ∉ F)

/-- Number of `a`-holes disjoint from `E`. -/
def haCount (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (E : Finset (Fin n)) : ℕ :=
  ((holesA r F a b).filter (Disjoint E ·)).card

/-- Number of `b`-holes disjoint from `E`. -/
def hbCount (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (E : Finset (Fin n)) : ℕ :=
  ((holesB r F a b).filter (Disjoint E ·)).card

/-- Link defect `ε'(E) = h_a(E) + h_b(E) - C`. -/
def epsPrime (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (E : Finset (Fin n)) : ℕ :=
  haCount r F a b E + hbCount r F a b E - (2 * r - 1).choose (r - 1)

/-- Ordered complementary escape pairs inside `Y \ M`. -/
def kappa2 (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  ((escapes F a b).filter (fun E => Disjoint E M ∧ (YOf a b \ M) \ E ∈ escapes F a b)).card

/-- Unordered complementary escape pairs `κ(M)` inside `Y \ M`. -/
def kappa (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  kappa2 F a b M / 2

/-- Ordered complementary non-escape pairs inside `Y \ M`. -/
def omega2 (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  (((YOf a b \ M).powersetCard r \ escapes F a b).filter
    (fun E => (YOf a b \ M) \ E ∉ escapes F a b)).card

/-- Unordered complementary non-escape pairs `ω(M)` inside `Y \ M`. -/
def omegaCount (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  omega2 r F a b M / 2

lemma YOf_comm (a b : Fin n) : YOf a b = YOf b a := by
  simp [YOf, pair_comm]

lemma YOf_card {r : ℕ} (hn : n = 3 * r + 1) {a b : Fin n} (hab : a ≠ b) :
    (YOf a b).card = 3 * r - 1 := by
  rw [YOf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]
  omega

lemma notMem_YOf_left (a b : Fin n) : a ∉ YOf a b := by simp [YOf]

lemma notMem_YOf_right (a b : Fin n) : b ∉ YOf a b := by simp [YOf]

lemma escapes_comm (F : Finset (Finset (Fin n))) (a b : Fin n) :
    escapes F a b = escapes F b a := by
  simp [escapes, YOf_comm]

lemma holesA_comm (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) :
    holesA r F b a = holesB r F a b := by
  simp [holesA, holesB, YOf_comm]

lemma kappa_comm (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) :
    kappa F b a M = kappa F a b M := by
  simp [kappa, kappa2, escapes_comm, YOf_comm]

/-- For an escape `E`, every neighbour in the disjointness graph on `Y \ E` of a set
present for `b` is a hole for `a`. -/
theorem link_neighbors_subset_holesA {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b)
    {E : Finset (Fin n)} (hE : E ∈ escapes F a b) :
    let W := YOf a b \ E
    let Pb := (W.powersetCard (r - 1)).filter (fun M => insert b M ∈ F)
    (W.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ Pb, Disjoint M M') ⊆
      (W.powersetCard (r - 1)).filter (fun M' => insert a M' ∉ F) := by
  classical
  intro W Pb M' hM'
  obtain ⟨hM'W, M, hMPb, hdis⟩ := mem_filter.mp hM'
  refine mem_filter.mpr ⟨hM'W, ?_⟩
  intro haM'
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  obtain ⟨hMW, hbM⟩ := mem_filter.mp hMPb
  have hMsubW : M ⊆ W := (mem_powersetCard.mp hMW).1
  have hM'subW : M' ⊆ W := (mem_powersetCard.mp hM'W).1
  have hMY : M ⊆ YOf a b := hMsubW.trans sdiff_subset
  have hM'Y : M' ⊆ YOf a b := hM'subW.trans sdiff_subset
  have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
  have hbE : b ∉ E := fun h => notMem_YOf_right a b (hEY h)
  have haM : a ∉ M := fun h => notMem_YOf_left a b (hMY h)
  have hbM' : b ∉ M' := fun h => notMem_YOf_right a b (hM'Y h)
  have hEne : E.Nonempty := by rw [← card_pos, rank E hEF]; omega
  have haM'ne : (insert a M').Nonempty := insert_nonempty a M'
  have d1 : Disjoint E (insert a M') :=
    disjoint_insert_right.mpr ⟨haE, disjoint_sdiff.mono_right hM'subW⟩
  have d2 : Disjoint E (insert b M) :=
    disjoint_insert_right.mpr ⟨hbE, disjoint_sdiff.mono_right hMsubW⟩
  have d3 : Disjoint (insert a M') (insert b M) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, hbM', hdis.symm⟩
    intro h
    rcases mem_insert.mp h with h | h
    · exact hab h
    · exact haM h
  exact no_three F free hEF haM' hbM hEne haM'ne d1 d2 d3

/-- Holes disjoint from `E` are the holes inside `W = Y \ E`. -/
lemma filter_holes_eq_sdiff {r : ℕ} (F : Finset (Finset (Fin n))) (a b c : Fin n)
    (E : Finset (Fin n)) :
    (((YOf a b).powersetCard (r - 1)).filter (fun M => insert c M ∉ F)).filter (Disjoint E ·) =
      ((YOf a b \ E).powersetCard (r - 1)).filter (fun M => insert c M ∉ F) := by
  ext M
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3⟩
  · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4.symm⟩

/-- Nonnegativity of `ε'(E)`: for every escape `E`, `C ≤ h_a(E) + h_b(E)`. -/
theorem epsPrime_nonneg {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b)
    {E : Finset (Fin n)} (hE : E ∈ escapes F a b) :
    (2 * r - 1).choose (r - 1) ≤ haCount r F a b E + hbCount r F a b E := by
  classical
  set W := YOf a b \ E
  have hEF : E ∈ F := (mem_filter.mp hE).1
  have hEY : E ⊆ YOf a b := (mem_filter.mp hE).2
  have hW : W.card = 2 * r - 1 := by
    rw [card_sdiff_of_subset hEY, YOf_card hn hab, rank E hEF]
    omega
  set Pb := (W.powersetCard (r - 1)).filter (fun M => insert b M ∈ F)
  set NPb := (W.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ Pb, Disjoint M M')
  have h1 : Pb.card ≤ NPb.card :=
    disj_neighbors_card_ge (by omega) W hW Pb (filter_subset _ _)
  have h2 : NPb.card ≤ ((W.powersetCard (r - 1)).filter (fun M' => insert a M' ∉ F)).card :=
    card_le_card (link_neighbors_subset_holesA hr F rank free hab hE)
  have hsplitB : Pb.card + ((W.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)).card =
      (2 * r - 1).choose (r - 1) := by
    rw [card_filter_add_card_filter_not, card_powersetCard, hW]
  have hha : haCount r F a b E = ((W.powersetCard (r - 1)).filter (fun M => insert a M ∉ F)).card := by
    unfold haCount holesA
    rw [filter_holes_eq_sdiff]
  have hhb : hbCount r F a b E = ((W.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)).card := by
    unfold hbCount holesB
    rw [filter_holes_eq_sdiff]
  rw [hha, hhb]
  omega

/-- Exact star-vs-holes partition identity in `ℕ`:
`F.card + |H_a| + |H_b| + |H_ab| = Star + |𝒜|`. -/
theorem star_card_eq {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    {a b : Fin n} (hab : a ≠ b) :
    F.card + (holesA r F a b).card + (holesB r F a b).card + (holesAB r F a b).card =
      ((3 * r + 1).choose r - (3 * r - 1).choose r) + (escapes F a b).card := by
  classical
  set Y := YOf a b
  have hY : Y.card = 3 * r - 1 := YOf_card hn hab
  have haY : a ∉ Y := notMem_YOf_left a b
  have hbY : b ∉ Y := notMem_YOf_right a b
  set hits := (univ : Finset (Fin n)).powersetCard r \ Y.powersetCard r
  have hhits_card : hits.card = (3 * r + 1).choose r - (3 * r - 1).choose r := by
    rw [card_sdiff_of_subset (powersetCard_mono (subset_univ Y)), card_powersetCard,
      card_powersetCard, card_univ, Fintype.card_fin, hY, hn]
  set Ia := (holesA r F a b).image (insert a)
  set Ib := (holesB r F a b).image (insert b)
  set Iab := (holesAB r F a b).image (fun Q => insert a (insert b Q))
  have hIa_card : Ia.card = (holesA r F a b).card := by
    apply card_image_of_injOn
    intro M hM M' hM' heq
    have hm1 : a ∉ M := fun h => haY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
    have hm2 : a ∉ M' := fun h => haY ((mem_powersetCard.mp (mem_filter.mp hM').1).1 h)
    simpa [erase_insert hm1, erase_insert hm2] using congrArg (·.erase a) heq
  have hIb_card : Ib.card = (holesB r F a b).card := by
    apply card_image_of_injOn
    intro M hM M' hM' heq
    have hm1 : b ∉ M := fun h => hbY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
    have hm2 : b ∉ M' := fun h => hbY ((mem_powersetCard.mp (mem_filter.mp hM').1).1 h)
    simpa [erase_insert hm1, erase_insert hm2] using congrArg (·.erase b) heq
  have hIab_card : Iab.card = (holesAB r F a b).card := by
    apply card_image_of_injOn
    intro Q hQ Q' hQ' heq
    have hq1 : Q ⊆ Y := (mem_powersetCard.mp (mem_filter.mp hQ).1).1
    have hq2 : Q' ⊆ Y := (mem_powersetCard.mp (mem_filter.mp hQ').1).1
    have hb1 : b ∉ Q := fun h => hbY (hq1 h)
    have hb2 : b ∉ Q' := fun h => hbY (hq2 h)
    have ha1 : a ∉ insert b Q := by
      intro h; rcases mem_insert.mp h with h | h
      · exact hab h
      · exact haY (hq1 h)
    have ha2 : a ∉ insert b Q' := by
      intro h; rcases mem_insert.mp h with h | h
      · exact hab h
      · exact haY (hq2 h)
    have hstep : insert b Q = insert b Q' := by
      simpa [erase_insert ha1, erase_insert ha2] using congrArg (·.erase a) heq
    simpa [erase_insert hb1, erase_insert hb2] using congrArg (·.erase b) hstep
  have hunion : Ia ∪ Ib ∪ Iab = hits \ F := by
    ext X
    simp only [mem_union, mem_sdiff, mem_powersetCard, subset_univ, true_and, hits]
    constructor
    · rintro ((hX | hX) | hX)
      · obtain ⟨M, hM, rfl⟩ := mem_image.mp hX
        obtain ⟨hMY, hnotF⟩ := mem_filter.mp hM
        obtain ⟨hMsub, hMc⟩ := mem_powersetCard.mp hMY
        have haM : a ∉ M := fun h => haY (hMsub h)
        refine ⟨⟨by rw [card_insert_of_notMem haM, hMc]; omega, ?_⟩, hnotF⟩
        intro h
        exact haY (h.1 (mem_insert_self a M))
      · obtain ⟨M, hM, rfl⟩ := mem_image.mp hX
        obtain ⟨hMY, hnotF⟩ := mem_filter.mp hM
        obtain ⟨hMsub, hMc⟩ := mem_powersetCard.mp hMY
        have hbM : b ∉ M := fun h => hbY (hMsub h)
        refine ⟨⟨by rw [card_insert_of_notMem hbM, hMc]; omega, ?_⟩, hnotF⟩
        intro h
        exact hbY (h.1 (mem_insert_self b M))
      · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hX
        obtain ⟨hQY, hnotF⟩ := mem_filter.mp hQ
        obtain ⟨hQsub, hQc⟩ := mem_powersetCard.mp hQY
        have hbQ : b ∉ Q := fun h => hbY (hQsub h)
        have haQ : a ∉ insert b Q := by
          intro h; rcases mem_insert.mp h with h | h
          · exact hab h
          · exact haY (hQsub h)
        refine ⟨⟨by rw [card_insert_of_notMem haQ, card_insert_of_notMem hbQ, hQc]; omega, ?_⟩, hnotF⟩
        intro h
        exact haY (h.1 (mem_insert_self a _))
    · rintro ⟨⟨hXc, hnotY⟩, hnotF⟩
      have hhit : a ∈ X ∨ b ∈ X := by
        by_contra h
        push Not at h
        apply hnotY
        refine ⟨?_, hXc⟩
        intro x hx
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact h.1 hx
        · exact h.2 hx
      by_cases haX : a ∈ X
      · by_cases hbX : b ∈ X
        · refine Or.inr (mem_image.mpr ⟨(X.erase a).erase b, ?_, ?_⟩)
          · have hbEa : b ∈ X.erase a := mem_erase.mpr ⟨hab.symm, hbX⟩
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
            · intro x hx
              have h1 := mem_erase.mp hx
              have h2 := mem_erase.mp h1.2
              refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
              simp [h1.1, h2.1]
            · rw [card_erase_of_mem hbEa, card_erase_of_mem haX, hXc]; omega
            · rwa [insert_erase hbEa, insert_erase haX]
          · have hbEa : b ∈ X.erase a := mem_erase.mpr ⟨hab.symm, hbX⟩
            rw [insert_erase hbEa, insert_erase haX]
        · refine Or.inl (Or.inl (mem_image.mpr ⟨X.erase a, ?_, insert_erase haX⟩))
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            have h1 := mem_erase.mp hx
            refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨h1.1, fun h => hbX (h ▸ h1.2)⟩
          · rw [card_erase_of_mem haX, hXc]
          · rwa [insert_erase haX]
      · have hbX : b ∈ X := hhit.resolve_left haX
        refine Or.inl (Or.inr (mem_image.mpr ⟨X.erase b, ?_, insert_erase hbX⟩))
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          have h1 := mem_erase.mp hx
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => haX (h ▸ h1.2), h1.1⟩
        · rw [card_erase_of_mem hbX, hXc]
        · rwa [insert_erase hbX]
  have hd1 : Disjoint Ia Ib := by
    rw [disjoint_left]
    intro X h1 h2
    obtain ⟨M, hM, rfl⟩ := mem_image.mp h1
    obtain ⟨M', hM', heq⟩ := mem_image.mp h2
    have haIn : a ∈ insert b M' := heq ▸ mem_insert_self a M
    rcases mem_insert.mp haIn with h | h
    · exact hab h
    · exact haY ((mem_powersetCard.mp (mem_filter.mp hM').1).1 h)
  have hd2 : Disjoint (Ia ∪ Ib) Iab := by
    rw [disjoint_left]
    intro X h1 h2
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp h2
    rcases mem_union.mp h1 with h1 | h1
    · obtain ⟨M, hM, heq⟩ := mem_image.mp h1
      have hbIn : b ∈ insert a M := heq.symm ▸ mem_insert_of_mem (mem_insert_self b Q)
      rcases mem_insert.mp hbIn with h | h
      · exact hab h.symm
      · exact hbY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
    · obtain ⟨M, hM, heq⟩ := mem_image.mp h1
      have haIn : a ∈ insert b M := heq.symm ▸ mem_insert_self a (insert b Q)
      rcases mem_insert.mp haIn with h | h
      · exact hab h
      · exact haY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
  have hmiss : (hits \ F).card =
      (holesA r F a b).card + (holesB r F a b).card + (holesAB r F a b).card := by
    rw [← hunion, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      hIa_card, hIb_card, hIab_card]
  have hFsplit : F \ escapes F a b = hits ∩ F := by
    ext X
    simp only [mem_sdiff, mem_inter, escapes, mem_filter, hits, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · rintro ⟨hXF, hnot⟩
      exact ⟨⟨rank X hXF, fun h => hnot ⟨hXF, h.1⟩⟩, hXF⟩
    · rintro ⟨⟨_, hnotY⟩, hXF⟩
      exact ⟨hXF, fun h => hnotY ⟨h.2, rank X hXF⟩⟩
  have e1 := card_sdiff_add_card_eq_card (filter_subset (· ⊆ Y) F)
  have e2 := card_sdiff_add_card_inter hits F
  change (F \ escapes F a b).card + (escapes F a b).card = F.card at e1
  rw [hFsplit] at e1
  rw [hhits_card] at e2
  omega

/-- Exact complementary-pair identity for a hole `M ∈ Y.powersetCard (r - 1)`:
`A_M.card + ω(M) = C + κ(M)`, with `kappa2 = 2 * κ` and `omega2 = 2 * ω`. -/
theorem compl_pair_exact {r : ℕ} (hr : 1 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    {a b : Fin n} (hab : a ≠ b) {M : Finset (Fin n)} (hM : M ∈ (YOf a b).powersetCard (r - 1)) :
    2 * kappa F a b M = kappa2 F a b M ∧
    2 * omegaCount r F a b M = omega2 r F a b M ∧
    ((escapes F a b).filter (fun E => Disjoint E M)).card + omegaCount r F a b M =
      (2 * r - 1).choose (r - 1) + kappa F a b M := by
  classical
  set Y := YOf a b
  set Z := Y \ M
  obtain ⟨hMY, hMc⟩ := mem_powersetCard.mp hM
  have hZ : Z.card = 2 * r := by
    rw [card_sdiff_of_subset hMY, YOf_card hn hab, hMc]
    omega
  set U := Z.powersetCard r
  have hUcard : U.card = 2 * (2 * r - 1).choose (r - 1) := by
    rw [card_powersetCard, hZ, central_double r hr]
  set S := (escapes F a b).filter (fun E => Disjoint E M)
  have hSU : S ⊆ U := by
    intro E hE
    obtain ⟨hEsc, hdis⟩ := mem_filter.mp hE
    obtain ⟨hEF, hEY⟩ := mem_filter.mp hEsc
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hEY, hdis⟩, rank E hEF⟩
  have hmemS (E : Finset (Fin n)) (hEU : E ∈ U) : E ∈ S ↔ E ∈ escapes F a b := by
    obtain ⟨hEZ, _⟩ := mem_powersetCard.mp hEU
    obtain ⟨_, hdis⟩ := subset_sdiff.mp hEZ
    simp only [S, mem_filter, and_iff_left hdis]
  have hcompU (E : Finset (Fin n)) (hEU : E ∈ U) : Z \ E ∈ U := by
    obtain ⟨hEZ, hEc⟩ := mem_powersetCard.mp hEU
    refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hEZ, hZ, hEc]
    omega
  have hcomp_invol (E : Finset (Fin n)) (hEU : E ∈ U) : Z \ (Z \ E) = E :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hEU).1
  have hcomp_ne (E : Finset (Fin n)) (hEU : E ∈ U) : Z \ E ≠ E := by
    intro heq
    have hEne : E.Nonempty := by rw [← card_pos, (mem_powersetCard.mp hEU).2]; omega
    obtain ⟨x, hx⟩ := hEne
    have : x ∈ Z \ E := heq.symm ▸ hx
    exact (mem_sdiff.mp this).2 hx
  set S' := S.image (fun E => Z \ E)
  have hS'card : S'.card = S.card := by
    apply card_image_of_injOn
    intro E hE E' hE' heq
    have h1 := hcomp_invol E (hSU hE)
    have h2 := hcomp_invol E' (hSU hE')
    simp only at heq
    rw [← h1, heq, h2]
  have hS'U : S' ⊆ U := by
    intro X hX
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hX
    exact hcompU E (hSU hE)
  set K := (escapes F a b).filter (fun E => Disjoint E M ∧ Z \ E ∈ escapes F a b)
  have hKeq : S ∩ S' = K := by
    ext E
    simp only [mem_inter, S', mem_image, K, mem_filter]
    constructor
    · rintro ⟨hES, ⟨E', hE'S, rfl⟩⟩
      have h1 := mem_filter.mp hES
      have h2 := mem_filter.mp hE'S
      refine ⟨h1.1, h1.2, ?_⟩
      rw [hcomp_invol E' (hSU hE'S)]
      exact h2.1
    · rintro ⟨hEsc, hdis, hcompEsc⟩
      have hES : E ∈ S := mem_filter.mpr ⟨hEsc, hdis⟩
      refine ⟨hES, ⟨Z \ E, ?_, hcomp_invol E (hSU hES)⟩⟩
      exact (hmemS (Z \ E) (hcompU E (hSU hES))).mpr hcompEsc
  set O := (U \ escapes F a b).filter (fun E => Z \ E ∉ escapes F a b)
  have hOeq : U \ (S ∪ S') = O := by
    ext E
    simp only [mem_sdiff, mem_union, S', mem_image, O, mem_filter]
    constructor
    · rintro ⟨hEU, hnot⟩
      push Not at hnot
      refine ⟨⟨hEU, fun h => hnot.1 ((hmemS E hEU).mpr h)⟩, fun h => ?_⟩
      apply hnot.2 (Z \ E)
      · exact (hmemS (Z \ E) (hcompU E hEU)).mpr h
      · exact hcomp_invol E hEU
    · rintro ⟨⟨hEU, hnotE⟩, hnotC⟩
      refine ⟨hEU, ?_⟩
      intro h
      rcases h with hES | ⟨E', hE'S, rfl⟩
      · exact hnotE ((hmemS E hEU).mp hES)
      · have hE'U := hSU hE'S
        rw [hcomp_invol E' hE'U] at hnotC
        exact hnotC ((hmemS E' hE'U).mp hE'S)
  have hKeven : 2 * (K.card / 2) = K.card := by
    apply even_card_of_fixed_point_free_invol K (fun E => Z \ E)
    · intro E hE
      have hEU : E ∈ U := hSU (mem_inter.mp (hKeq.symm ▸ hE)).1
      obtain ⟨hEsc, _, hcompEsc⟩ := mem_filter.mp hE
      have hcompU' := hcompU E hEU
      have hcompDis : Disjoint (Z \ E) M := (subset_sdiff.mp (mem_powersetCard.mp hcompU').1).2
      refine mem_filter.mpr ⟨hcompEsc, hcompDis, ?_⟩
      rw [hcomp_invol E hEU]
      exact hEsc
    · intro E hE
      exact hcomp_invol E (hSU (mem_inter.mp (hKeq.symm ▸ hE)).1)
    · intro E hE
      exact hcomp_ne E (hSU (mem_inter.mp (hKeq.symm ▸ hE)).1)
  have hOeven : 2 * (O.card / 2) = O.card := by
    apply even_card_of_fixed_point_free_invol O (fun E => Z \ E)
    · intro E hE
      obtain ⟨hEU', hnotC⟩ := mem_filter.mp hE
      obtain ⟨hEU, hnotE⟩ := mem_sdiff.mp hEU'
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcompU E hEU, hnotC⟩, ?_⟩
      rw [hcomp_invol E hEU]
      exact hnotE
    · intro E hE
      exact hcomp_invol E (mem_sdiff.mp (mem_filter.mp hE).1).1
    · intro E hE
      exact hcomp_ne E (mem_sdiff.mp (mem_filter.mp hE).1).1
  have h1 := card_union_add_card_inter S S'
  have h2 := card_sdiff_add_card_eq_card (union_subset hSU hS'U)
  rw [hKeq, hS'card] at h1
  rw [hOeq, hUcard] at h2
  refine ⟨hKeven, hOeven, ?_⟩
  change S.card + O.card / 2 = (2 * r - 1).choose (r - 1) + K.card / 2
  omega

/-- Every complementary escape pair forces its leftover `(r - 1)`-set to be a hole for `a`,
so `∑_{M ∈ H_a} κ(M) = dp(𝒜)`. -/
theorem sum_kappa_holesA {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    ∑ M ∈ holesA r F a b, kappa F a b M = dp (escapes F a b) := by
  classical
  set Y := YOf a b
  set 𝒜 := escapes F a b
  set Ha := holesA r F a b
  have hY : Y.card = 3 * r - 1 := YOf_card hn hab
  have h2sum : 2 * ∑ M ∈ Ha, kappa F a b M = ∑ M ∈ Ha, kappa2 F a b M := by
    rw [mul_sum]
    apply sum_congr rfl
    intro M hM
    exact (compl_pair_exact (by omega) hn F rank hab (mem_filter.mp hM).1).1
  have hne : ∀ E ∈ 𝒜, E.Nonempty := by
    intro E hE
    rw [← card_pos, rank E (mem_filter.mp hE).1]
    omega
  have hdp : dp2 𝒜 = 2 * dp 𝒜 := dp2_eq_two_mul_dp 𝒜 hne
  suffices h : ∑ M ∈ Ha, kappa2 F a b M = dp2 𝒜 by omega
  rw [dp2_eq_sum]
  have hswap : ∑ M ∈ Ha, kappa2 F a b M =
      ∑ E ∈ 𝒜, (Ha.filter (fun M => Disjoint E M ∧ (Y \ M) \ E ∈ 𝒜)).card := by
    unfold kappa2
    simp_rw [card_filter]
    rw [sum_comm]
  rw [hswap]
  apply sum_congr rfl
  intro E hE
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  have hEc : E.card = r := rank E hEF
  apply card_bij (fun M _ => (Y \ M) \ E)
  · intro M hM
    obtain ⟨_, _, hcomp⟩ := mem_filter.mp hM
    exact mem_filter.mpr ⟨hcomp, disjoint_sdiff⟩
  · intro M₁ hM₁ M₂ hM₂ heq
    have h1 := mem_filter.mp hM₁
    have h2 := mem_filter.mp hM₂
    have hM₁Y : M₁ ⊆ Y := (mem_powersetCard.mp (mem_filter.mp h1.1).1).1
    have hM₂Y : M₂ ⊆ Y := (mem_powersetCard.mp (mem_filter.mp h2.1).1).1
    have key (M : Finset (Fin n)) (hMY : M ⊆ Y) (hdis : Disjoint E M) :
        (Y \ E) \ ((Y \ M) \ E) = M := by
      ext x
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hy, he⟩, h⟩
        by_contra hx
        exact h ⟨⟨hy, hx⟩, he⟩
      · intro hx
        exact ⟨⟨hMY hx, fun he => disjoint_left.mp hdis he hx⟩, fun h => h.1.2 hx⟩
    rw [← key M₁ hM₁Y h1.2.1, heq, key M₂ hM₂Y h2.2.1]
  · intro E₂ hE₂
    obtain ⟨hE₂𝒜, hdis⟩ := mem_filter.mp hE₂
    obtain ⟨hE₂F, hE₂Y⟩ := mem_filter.mp hE₂𝒜
    let M := (Y \ E) \ E₂
    have hMY : M ⊆ Y := sdiff_subset.trans sdiff_subset
    have hE₂subYE : E₂ ⊆ Y \ E := subset_sdiff.mpr ⟨hE₂Y, hdis.symm⟩
    have hMc : M.card = r - 1 := by
      rw [card_sdiff_of_subset hE₂subYE, card_sdiff_of_subset hEY, hY, hEc, rank E₂ hE₂F]
      omega
    have hdisEM : Disjoint E M := disjoint_sdiff.mono_right sdiff_subset
    have hdisE₂M : Disjoint E₂ M := disjoint_sdiff
    have haMnotF : insert a M ∉ F := by
      intro haMF
      have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
      have haE₂ : a ∉ E₂ := fun h => notMem_YOf_left a b (hE₂Y h)
      have hEne : E.Nonempty := by rw [← card_pos, hEc]; omega
      have hE₂ne : E₂.Nonempty := by rw [← card_pos, rank E₂ hE₂F]; omega
      exact no_three F free hEF hE₂F haMF hEne hE₂ne hdis
        (disjoint_insert_right.mpr ⟨haE, hdisEM⟩)
        (disjoint_insert_right.mpr ⟨haE₂, hdisE₂M⟩)
    have hcomp : (Y \ M) \ E = E₂ := by
      ext x
      simp only [M, mem_sdiff]
      constructor
      · rintro ⟨⟨hy, hnot⟩, hxE⟩
        by_contra hxE₂
        exact hnot ⟨⟨hy, hxE⟩, hxE₂⟩
      · intro hxE₂
        exact ⟨⟨hE₂Y hxE₂, fun h => h.2 hxE₂⟩, fun hxE => disjoint_left.mp hdis hxE hxE₂⟩
    refine ⟨M, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hMY, hMc⟩, haMnotF⟩,
      hdisEM, hcomp ▸ hE₂𝒜⟩, hcomp⟩

/-- Symmetric form for `H_b`: `∑_{M ∈ H_b} κ(M) = dp(𝒜)`. -/
theorem sum_kappa_holesB {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    ∑ M ∈ holesB r F a b, kappa F a b M = dp (escapes F a b) := by
  rw [← holesA_comm, ← escapes_comm F b a]
  simpa [kappa_comm] using sum_kappa_holesA hr hn F rank free hab.symm

/-- **Identity (I2) in `ℕ`**:
`C * Star + 2 * dp = C * |F| + C * |H_ab| + ∑_{E ∈ 𝒜} ε'(E) + ∑_{M ∈ H_a} ω(M) + ∑_{M ∈ H_b} ω(M)`. -/
theorem identity_I2_nat {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    (2 * r - 1).choose (r - 1) * ((3 * r + 1).choose r - (3 * r - 1).choose r) +
        2 * dp (escapes F a b) =
      (2 * r - 1).choose (r - 1) * F.card +
      (2 * r - 1).choose (r - 1) * (holesAB r F a b).card +
      (∑ E ∈ escapes F a b, epsPrime r F a b E) +
      (∑ M ∈ holesA r F a b, omegaCount r F a b M) +
      (∑ M ∈ holesB r F a b, omegaCount r F a b M) := by
  classical
  set C := (2 * r - 1).choose (r - 1)
  set Star := (3 * r + 1).choose r - (3 * r - 1).choose r
  set 𝒜 := escapes F a b
  set Ha := holesA r F a b
  set Hb := holesB r F a b
  set Hab := holesAB r F a b
  -- Step 1: sum h_a(E) + h_b(E) = C + ε'(E) over escapes
  have hsum_eps : (∑ E ∈ 𝒜, haCount r F a b E) + (∑ E ∈ 𝒜, hbCount r F a b E) =
      C * 𝒜.card + ∑ E ∈ 𝒜, epsPrime r F a b E := by
    rw [← sum_add_distrib]
    have hper : ∀ E ∈ 𝒜, haCount r F a b E + hbCount r F a b E = C + epsPrime r F a b E := by
      intro E hE
      have hge := epsPrime_nonneg hr hn F rank free hab hE
      unfold epsPrime
      omega
    rw [sum_congr rfl hper, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  -- Step 2: swap order of counting for Ha and Hb
  have hswapA : ∑ E ∈ 𝒜, haCount r F a b E =
      ∑ M ∈ Ha, (𝒜.filter (fun E => Disjoint E M)).card := by
    unfold haCount
    simp_rw [card_filter]
    rw [sum_comm]
  have hswapB : ∑ E ∈ 𝒜, hbCount r F a b E =
      ∑ M ∈ Hb, (𝒜.filter (fun E => Disjoint E M)).card := by
    unfold hbCount
    simp_rw [card_filter]
    rw [sum_comm]
  -- Step 3: per-hole complementary-pair identity summed over Ha and Hb
  have hsumA : (∑ M ∈ Ha, (𝒜.filter (fun E => Disjoint E M)).card) +
      (∑ M ∈ Ha, omegaCount r F a b M) = C * Ha.card + dp 𝒜 := by
    rw [← sum_add_distrib]
    have hper : ∀ M ∈ Ha, (𝒜.filter (fun E => Disjoint E M)).card + omegaCount r F a b M =
        C + kappa F a b M := fun M hM =>
      (compl_pair_exact (by omega) hn F rank hab (mem_filter.mp hM).1).2.2
    rw [sum_congr rfl hper, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
      sum_kappa_holesA hr hn F rank free hab]
  have hsumB : (∑ M ∈ Hb, (𝒜.filter (fun E => Disjoint E M)).card) +
      (∑ M ∈ Hb, omegaCount r F a b M) = C * Hb.card + dp 𝒜 := by
    rw [← sum_add_distrib]
    have hper : ∀ M ∈ Hb, (𝒜.filter (fun E => Disjoint E M)).card + omegaCount r F a b M =
        C + kappa F a b M := fun M hM =>
      (compl_pair_exact (by omega) hn F rank hab (mem_filter.mp hM).1).2.2
    rw [sum_congr rfl hper, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
      sum_kappa_holesB hr hn F rank free hab]
  -- Step 4: combine with F.card + |Ha| + |Hb| + |Hab| = Star + |𝒜|
  have hstar := star_card_eq hr hn F rank hab
  have hstarC : C * F.card + C * Ha.card + C * Hb.card + C * Hab.card =
      C * Star + C * 𝒜.card := by
    calc C * F.card + C * Ha.card + C * Hb.card + C * Hab.card
        = C * (F.card + Ha.card + Hb.card + Hab.card) := by ring
      _ = C * (Star + 𝒜.card) := by rw [hstar]
      _ = C * Star + C * 𝒜.card := by ring
  omega

end IdentitySetup

end Erdos1020.Neon.S2APureLean

/-
# Hypothesis `(A-pure)` and its structural properties

For rank `r`, ground set `Fin (3*r - 1)`, and a down-shifted family `𝒜` of `r`-subsets:
* `leftoverM r 𝒜` is the set `ℳ(𝒜)` of complements `univ \ (E₁ ∪ E₂)` of disjoint pairs in `𝒜`;
* `deadSet r 𝒜` is the `(r - 2)`-shadow `D(𝒜) = ∂ℳ(𝒜)`;
* `fplus r 𝒟` is the set of `(r - 1)`-subsets containing a member of `𝒟`;
* `full r 𝒟` is the set of `r`-subsets whose `(r - 1)`-subsets all lie in `fplus r 𝒟`;
* `S2 r 𝒟 E` counts `(r - 1)`-subsets `M ⊆ univ \ E` with `M ∈ fplus r 𝒟` and `(univ \ E) \ M ∈ full r 𝒟`.

This module proves:
* Theorem 1.1(1): `leftoverM r 𝒜` and `deadSet r 𝒜` are automatically shift-up-closed (`deadSet_isUpShifted`).
* Theorem 1.1(2): Exact min/max collapse characterizations of `fplus` and `full`
  (`mem_fplus_iff_erase_min`, `mem_full_iff_erase_min_max`).
* Theorem 1.3 at `r = 3`: Unconditional proof of `APure 3` for all families (`apure_three_any`, `apure_three`).
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- A family of subsets of `Fin m` is down-shifted (a shift down-set). -/
def IsDownShifted {m : ℕ} (𝒜 : Finset (Finset (Fin m))) : Prop :=
  ∀ E ∈ 𝒜, ∀ i j : Fin m, i < j → i ∉ E → j ∈ E → insert i (E.erase j) ∈ 𝒜

/-- A family of subsets of `Fin m` is up-shifted (a shift up-set). -/
def IsUpShifted {m : ℕ} (𝒟 : Finset (Finset (Fin m))) : Prop :=
  ∀ Q ∈ 𝒟, ∀ i j : Fin m, i < j → i ∈ Q → j ∉ Q → insert j (Q.erase i) ∈ 𝒟

/- ### Bonus: Exact proof of `(A-pure)` at rank `r = 3` (Theorem 1.3, arbitrary `𝒜`) -/

end Erdos1020.Neon.S2APureLean

/-
# Shifted structure on pair `{0, 1}`: Lemma B and Lemma B7

For `r ≥ 2` and a down-shifted `r`-uniform family `F` on `Fin (3*r + 1)` with no 3-matching:
* `shift2 r : Fin (3*r - 1) ↪ Fin (3*r + 1)` sends `x ↦ x + 2`, identifying `Fin (3*r - 1)`
  order-isomorphically with `Y = univ \ {0, 1}`.
* `pullbackEscapes r F` is the down-shifted family `𝒜` of `r`-subsets of `Fin (3*r - 1)`
  corresponding to `escapes F 0 1`.
* **Lemma B** (`deadSet_map_mem_holesAB`, `card_deadSet_le_holesAB`): every `Q ∈ D(𝒜)` maps
  into `H_01 = holesAB r F 0 1`, so `|D(𝒜)| ≤ |H_01|`.
* **Shifted dead-set propagation** (`fplus_map_notMem_F`): every `M ∈ fplus r (D(𝒜))` maps
  to a dead `(r - 1)`-set (`insert 0 M_Y ∉ F` and `insert 1 M_Y ∉ F`).
* **Lemma B7** (`lemma_B7`, `sum_S2_le_sum_epsPrime`): for every escape `E ∈ 𝒜`,
  `S₂(Y \ E) ≤ ε'(E_Y)`.
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- Order-preserving embedding `Fin (3*r - 1) ↪ Fin (3*r + 1)` sending `x ↦ x + 2`. -/
def shift2 (r : ℕ) : Fin (3 * r - 1) ↪ Fin (3 * r + 1) :=
  ⟨fun x => ⟨x.val + 2, by omega⟩, fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩

@[simp] lemma shift2_val {r : ℕ} (x : Fin (3 * r - 1)) :
    (shift2 r x).val = x.val + 2 := rfl

end Erdos1020.Neon.S2APureLean

/-
# Exact `s = 2` Erdős Matching Conjecture at `r = 3` (`n = 10`) and `r = 4` (`n = 13`)

This module proves:
1. **Katona's `t`-intersecting shadow theorem** for down-shifted and up-shifted families
   (`katona_shadow_downshifted`, `katona_shadow_upshifted`): for all `1 ≤ t ≤ k`,
   `k * |ℱ| ≤ (k - t + 1) * |∂ ℱ|`.
2. **All-rank `s = 2` shifted structural inequalities** (`r ≥ 3`, `n = 3*r + 1`, pair `{0, 1}`):
   * `lemma_B1`: escapes disjoint from a fixed escape `E` are 3-intersecting;
   * `fact5_shadow`: `(r - 1) * α(E) ≤ (r - 2) * h_ab(E)`;
   * `lemma_B4_alpha`: `r * α(E) ≤ (r - 2) * |𝒫_2(E)|`;
   * `lemma_B4_eps`: `|𝒫_2(E)| ≤ (r - 1) * ε'(E)`;
   * `lemma_B4`: `r * α(E) ≤ (r - 1) * (r - 2) * ε'(E)`.
3. **Unconditional exact values**:
   * `s2_rank_three`: `Erdos1020.f 10 3 3 = 64` (1-line proof via Lemma B4);
   * `s2_rank_four`: `Erdos1020.f 13 4 3 = 385` (2-line proof via Fact 5 + Lemma B4:
     `(5/12 + 2/3) = 13/12 ≥ 1`).
-/

namespace Erdos1020.Neon.StarUpgradesLean

open Finset
open Erdos1020.Neon.S2APureLean

/- ## Part 1: Katona's `t`-Intersecting Shadow Theorem for Shifted Families -/

/-- The `(k - 1)`-shadow of a family `ℱ` of `k`-subsets of `Fin m`. -/
def shadowFin {m : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  ((univ : Finset (Fin m)).powersetCard (k - 1)).filter (fun B => ∃ A ∈ ℱ, B ⊆ A)

/-- Double-counting LYM lower bound on the shadow of any `k`-uniform family on `Fin m`:
`k * |ℱ| ≤ (m - (k - 1)) * |∂ ℱ|`. -/
theorem shadow_double_count {m k : ℕ} (hk : 1 ≤ k) (ℱ : Finset (Finset (Fin m)))
    (hℱ : ℱ ⊆ (univ : Finset (Fin m)).powersetCard k) :
    k * ℱ.card ≤ (m - (k - 1)) * (shadowFin k ℱ).card := by
  classical
  set sh := shadowFin k ℱ
  have hleft : k * ℱ.card = ∑ A ∈ ℱ, (sh.filter (fun B => B ⊆ A)).card := by
    rw [← mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro A hA
    have hAc : A.card = k := (mem_powersetCard.mp (hℱ hA)).2
    have heq : sh.filter (fun B => B ⊆ A) = A.powersetCard (k - 1) := by
      ext B
      simp only [sh, shadowFin, mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨⟨hBc, _⟩, hBA⟩; exact ⟨hBA, hBc⟩
      · rintro ⟨hBA, hBc⟩; exact ⟨⟨hBc, A, hA, hBA⟩, hBA⟩
    rw [heq, card_powersetCard, hAc, Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1),
      Nat.choose_one_right]
  have hswap : ∑ A ∈ ℱ, (sh.filter (fun B => B ⊆ A)).card =
      ∑ B ∈ sh, (ℱ.filter (fun A => B ⊆ A)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have hright : ∑ B ∈ sh, (ℱ.filter (fun A => B ⊆ A)).card ≤ (m - (k - 1)) * sh.card := by
    calc ∑ B ∈ sh, (ℱ.filter (fun A => B ⊆ A)).card
        ≤ ∑ _B ∈ sh, (m - (k - 1)) := by
          apply sum_le_sum
          intro B hB
          have hBc : B.card = k - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
          have hinj : (ℱ.filter (fun A => B ⊆ A)).card ≤ (univ \ B).card := by
            have hmaps : ∀ A ∈ ℱ.filter (fun A => B ⊆ A),
                ∃ x ∈ (univ : Finset (Fin m)) \ B, A = insert x B := by
              intro A hA
              obtain ⟨hAF, hBA⟩ := mem_filter.mp hA
              have hAc : A.card = k := (mem_powersetCard.mp (hℱ hAF)).2
              have hd : (A \ B).card = 1 := by rw [card_sdiff_of_subset hBA, hAc, hBc]; omega
              obtain ⟨x, hx⟩ := card_eq_one.mp hd
              have hxAB : x ∈ A \ B := hx ▸ mem_singleton_self x
              refine ⟨x, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxAB).2⟩, ?_⟩
              ext y
              simp only [mem_insert]
              constructor
              · intro hyA
                by_cases hyB : y ∈ B
                · exact Or.inr hyB
                · left
                  have : y ∈ A \ B := mem_sdiff.mpr ⟨hyA, hyB⟩
                  rwa [hx, mem_singleton] at this
              · rintro (rfl | hyB)
                · exact (mem_sdiff.mp hxAB).1
                · exact hBA hyB
            have hsub : ℱ.filter (fun A => B ⊆ A) ⊆ ((univ : Finset (Fin m)) \ B).image (fun x => insert x B) := by
              intro A hA
              obtain ⟨x, hx, rfl⟩ := hmaps A hA
              exact mem_image.mpr ⟨x, hx, rfl⟩
            exact (card_le_card hsub).trans card_image_le
          rwa [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hBc] at hinj
      _ = (m - (k - 1)) * sh.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Katona's `t`-intersecting shadow theorem for down-shifted families**:
for all `1 ≤ t ≤ k` and any down-shifted `t`-intersecting family `ℱ` of `k`-subsets of `Fin m`,
`k * |ℱ| ≤ (k - t + 1) * |∂ ℱ|`. -/
theorem katona_shadow_downshifted : ∀ (m k t : ℕ), 1 ≤ t → t ≤ k →
    ∀ (ℱ : Finset (Finset (Fin m))),
      ℱ ⊆ (univ : Finset (Fin m)).powersetCard k →
      IsDownShifted ℱ →
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, t ≤ (A ∩ B).card) →
      k * ℱ.card ≤ (k - t + 1) * (shadowFin k ℱ).card := by
  intro m
  induction m with
  | zero =>
    intro k t ht htk ℱ hℱ _ _
    have h0 : ℱ = ∅ := by
      ext A; simp only [notMem_empty, iff_false]
      intro hA
      have hAc : A.card = k := (mem_powersetCard.mp (hℱ hA)).2
      have h0' : A.card ≤ 0 := by simpa using A.card_le_univ
      omega
    simp [h0]
  | succ n ih =>
    intro k t ht htk ℱ hℱ hsh hint
    by_cases hsmall : n + 1 ≤ 2 * k - t
    · have hdc := shadow_double_count (by omega) ℱ hℱ
      have hle : n + 1 - (k - 1) ≤ k - t + 1 := by omega
      exact hdc.trans (Nat.mul_le_mul_right _ hle)
    · have hn_ge : 2 * k - t ≤ n := by omega
      let e : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
      let last : Fin (n + 1) := Fin.last n
      have hlast_not_map (A : Finset (Fin n)) : last ∉ A.map e := by
        intro h
        obtain ⟨x, _, heq⟩ := mem_map.mp h
        exact Fin.castSucc_ne_last x heq
      let ℱ₀ : Finset (Finset (Fin n)) :=
        ((univ : Finset (Fin n)).powersetCard k).filter (fun A => A.map e ∈ ℱ)
      let ℱ₁ : Finset (Finset (Fin n)) :=
        ((univ : Finset (Fin n)).powersetCard (k - 1)).filter (fun A => insert last (A.map e) ∈ ℱ)
      -- 1. ℱ.card = ℱ₀.card + ℱ₁.card
      have hcard_split : ℱ.card = ℱ₀.card + ℱ₁.card := by
        have hpart := card_filter_add_card_filter_not (s := ℱ) (fun A => last ∉ A)
        have h0 : (ℱ.filter (fun A => last ∉ A)).card = ℱ₀.card := by
          symm
          apply card_bij (fun A _ => A.map e)
          · intro A hA
            exact mem_filter.mpr ⟨(mem_filter.mp hA).2, hlast_not_map A⟩
          · intro A₁ _ A₂ _ heq
            exact map_injective e heq
          · intro B hB
            obtain ⟨hBF, hnotlast⟩ := mem_filter.mp hB
            have hBsub : B ⊆ (univ : Finset (Fin n)).map e := by
              intro y hy
              have hne : y ≠ last := fun h => hnotlast (h ▸ hy)
              exact mem_map.mpr ⟨y.castPred hne, mem_univ _, Fin.castSucc_castPred y hne⟩
            obtain ⟨A, _, rfl⟩ := subset_map_iff.mp hBsub
            have hAc : A.card = k := by
              have := (mem_powersetCard.mp (hℱ hBF)).2
              rwa [card_map] at this
            exact ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hAc⟩, hBF⟩, rfl⟩
        have h1 : (ℱ.filter (fun A => ¬ last ∉ A)).card = ℱ₁.card := by
          symm
          apply card_bij (fun A _ => insert last (A.map e))
          · intro A hA
            exact mem_filter.mpr ⟨(mem_filter.mp hA).2, not_not.mpr (mem_insert_self last _)⟩
          · intro A₁ _ A₂ _ heq
            have her := congrArg (·.erase last) heq
            rw [erase_insert (hlast_not_map A₁), erase_insert (hlast_not_map A₂)] at her
            exact map_injective e her
          · intro B hB
            obtain ⟨hBF, hlast⟩ := mem_filter.mp hB
            have hlast' : last ∈ B := not_not.mp hlast
            have hsub : B.erase last ⊆ (univ : Finset (Fin n)).map e := by
              intro y hy
              have hne : y ≠ last := (mem_erase.mp hy).1
              exact mem_map.mpr ⟨y.castPred hne, mem_univ _, Fin.castSucc_castPred y hne⟩
            obtain ⟨A, _, hAeq⟩ := subset_map_iff.mp hsub
            have hBeq : insert last (A.map e) = B := by
              rw [← hAeq, insert_erase hlast']
            have hAc : A.card = k - 1 := by
              have hBc := (mem_powersetCard.mp (hℱ hBF)).2
              have := card_erase_of_mem hlast'
              rw [hAeq, card_map] at this
              omega
            exact ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hAc⟩, hBeq.symm ▸ hBF⟩, hBeq⟩
        omega
      -- 2. (shadowFin k ℱ₀).card + (shadowFin (k-1) ℱ₁).card ≤ (shadowFin k ℱ).card
      have hshad_split : (shadowFin k ℱ₀).card + (shadowFin (k - 1) ℱ₁).card ≤
          (shadowFin k ℱ).card := by
        let S₀ := (shadowFin k ℱ₀).image (Finset.map e)
        let S₁ := (shadowFin (k - 1) ℱ₁).image (fun B => insert last (B.map e))
        have hS₀_card : S₀.card = (shadowFin k ℱ₀).card :=
          card_image_of_injective _ (map_injective e)
        have hS₁_card : S₁.card = (shadowFin (k - 1) ℱ₁).card := by
          apply card_image_of_injOn
          intro B₁ _ B₂ _ heq
          have her := congrArg (·.erase last) heq
          rw [erase_insert (hlast_not_map B₁), erase_insert (hlast_not_map B₂)] at her
          exact map_injective e her
        have hdis : Disjoint S₀ S₁ := by
          rw [disjoint_left]
          intro X hX0 hX1
          obtain ⟨B₀, _, rfl⟩ := mem_image.mp hX0
          obtain ⟨B₁, _, heq⟩ := mem_image.mp hX1
          exact hlast_not_map B₀ (heq ▸ mem_insert_self last _)
        have hsub0 : S₀ ⊆ shadowFin k ℱ := by
          intro X hX
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
          obtain ⟨hBpc, A, hA, hBA⟩ := mem_filter.mp hB
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
            by rw [card_map, (mem_powersetCard.mp hBpc).2]⟩,
            A.map e, (mem_filter.mp hA).2, map_subset_map.mpr hBA⟩
        have hsub1 : S₁ ⊆ shadowFin k ℱ := by
          intro X hX
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
          obtain ⟨hBpc, A, hA, hBA⟩ := mem_filter.mp hB
          have hBc : B.card = k - 1 - 1 := (mem_powersetCard.mp hBpc).2
          by_cases hk1 : k = 1
          · -- k = 1 implies ℱ₁ = ∅? Wait: if k = 1, t = 1, B = ∅, A = ∅, insert last ∅ ∈ ℱ
            -- Wait: if k = 1, k - 1 = 0, shadowFin 0 ℱ₁ has B.card = 0, so insert last B has card 1 ≠ 0!
            -- Note: when k = 1, t = 1, hn_ge says 1 ≤ n, and ℱ₁ has 0-sets, which can't be 1-intersecting!
            -- So ℱ₁ = ∅! Handle k = 1 cleanly right here:
            have hA0 : A.card = 0 := by
              have := (mem_powersetCard.mp (mem_filter.mp hA).1).2; omega
            have hAempty : A = ∅ := card_eq_zero.mp hA0
            -- Wait: for k = 1, t = 1, n ≥ 1: insert last ∅ ∈ ℱ implies by shifting insert 0 ∅ ∈ ℱ,
            -- disjoint from insert last ∅, contradicting 1-intersecting!
            have hlastF : ({last} : Finset (Fin (n + 1))) ∈ ℱ := by
              have hAF := (mem_filter.mp hA).2
              simpa [hAempty] using hAF
            have h0lt : (⟨0, by omega⟩ : Fin (n + 1)) < last := by
              simp [last, Fin.lt_def]; omega
            have h0not : (⟨0, by omega⟩ : Fin (n + 1)) ∉ ({last} : Finset (Fin (n + 1))) := by
              simp [Fin.ext_iff, last]; omega
            have h0F := hsh _ hlastF ⟨0, by omega⟩ last h0lt h0not (mem_singleton_self last)
            have hint0 := hint _ h0F _ hlastF
            have hinter : (insert (⟨0, by omega⟩ : Fin (n + 1)) (({last} : Finset (Fin (n + 1))).erase last) ∩
                {last}).card = 0 := by
              rw [erase_singleton, insert_empty_eq]
              rw [card_eq_zero, disjoint_iff_inter_eq_empty.mp]
              simp [Fin.ext_iff, last]; omega
            omega
          · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
              by rw [card_insert_of_notMem (hlast_not_map B), card_map, hBc]; omega⟩,
              insert last (A.map e), (mem_filter.mp hA).2,
              insert_subset_insert last (map_subset_map.mpr hBA)⟩
        rw [← hS₀_card, ← hS₁_card, ← card_union_of_disjoint hdis]
        exact card_le_card (union_subset hsub0 hsub1)
      -- 3. ℱ₀ is down-shifted and t-intersecting
      have hsh0 : IsDownShifted ℱ₀ := by
        intro A hA i j hij hi hj
        obtain ⟨hApc, hAF⟩ := mem_filter.mp hA
        have hi' : e i ∉ A.map e := by
          intro h; obtain ⟨x, hx, heq⟩ := mem_map.mp h; exact hi (e.injective heq ▸ hx)
        have hj' : e j ∈ A.map e := mem_map.mpr ⟨j, hj, rfl⟩
        have hlt : e i < e j := Fin.castSucc_lt_castSucc_iff.mpr hij
        have hmem := hsh (A.map e) hAF (e i) (e j) hlt hi' hj'
        have heq : (insert i (A.erase j)).map e = insert (e i) ((A.map e).erase (e j)) := by
          ext y
          simp only [mem_map, mem_insert, mem_erase]
          constructor
          · rintro ⟨z, rfl | ⟨hzj, hzA⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨e.injective.ne hzj, z, hzA, rfl⟩
          · rintro (rfl | ⟨hyj, z, hzA, rfl⟩)
            · exact ⟨i, Or.inl rfl, rfl⟩
            · exact ⟨z, Or.inr ⟨fun h => hyj (congrArg e h), hzA⟩, rfl⟩
        have hcard : (insert i (A.erase j)).card = k := by
          have hinot : i ∉ A.erase j := fun h => hi (mem_of_mem_erase h)
          rw [card_insert_of_notMem hinot, card_erase_of_mem hj, (mem_powersetCard.mp hApc).2]
          omega
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, heq ▸ hmem⟩
      have hint0 : ∀ A ∈ ℱ₀, ∀ B ∈ ℱ₀, t ≤ (A ∩ B).card := by
        intro A hA B hB
        have h := hint (A.map e) (mem_filter.mp hA).2 (B.map e) (mem_filter.mp hB).2
        rwa [← map_inter, card_map] at h
      have hbound0 : k * ℱ₀.card ≤ (k - t + 1) * (shadowFin k ℱ₀).card :=
        ih k t ht htk ℱ₀ (filter_subset _ _) hsh0 hint0
      -- 4. ℱ₁ is down-shifted and t-intersecting!
      have hsh1 : IsDownShifted ℱ₁ := by
        intro A hA i j hij hi hj
        obtain ⟨hApc, hAF⟩ := mem_filter.mp hA
        have hi' : e i ∉ insert last (A.map e) := by
          intro h
          rcases mem_insert.mp h with h | h
          · exact Fin.castSucc_ne_last i h
          · obtain ⟨x, hx, heq⟩ := mem_map.mp h; exact hi (e.injective heq ▸ hx)
        have hj' : e j ∈ insert last (A.map e) := mem_insert_of_mem (mem_map.mpr ⟨j, hj, rfl⟩)
        have hlt : e i < e j := Fin.castSucc_lt_castSucc_iff.mpr hij
        have hmem := hsh _ hAF (e i) (e j) hlt hi' hj'
        have heq : insert last ((insert i (A.erase j)).map e) =
            insert (e i) ((insert last (A.map e)).erase (e j)) := by
          ext y
          simp only [mem_insert, mem_map, mem_erase]
          constructor
          · rintro (rfl | ⟨z, rfl | ⟨hzj, hzA⟩, rfl⟩)
            · exact Or.inr ⟨(Fin.castSucc_ne_last j).symm, Or.inl rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨e.injective.ne hzj, Or.inr ⟨z, hzA, rfl⟩⟩
          · rintro (rfl | ⟨hyj, rfl | ⟨z, hzA, rfl⟩⟩)
            · exact Or.inr ⟨i, Or.inl rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨z, Or.inr ⟨fun h => hyj (congrArg e h), hzA⟩, rfl⟩
        have hcard : (insert i (A.erase j)).card = k - 1 := by
          have hinot : i ∉ A.erase j := fun h => hi (mem_of_mem_erase h)
          have hpos : 0 < A.card := card_pos.mpr ⟨j, hj⟩
          have hAc : A.card = k - 1 := (mem_powersetCard.mp hApc).2
          rw [card_insert_of_notMem hinot, card_erase_of_mem hj]
          omega
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, heq ▸ hmem⟩
      have hint1 : ∀ A ∈ ℱ₁, ∀ B ∈ ℱ₁, t ≤ (A ∩ B).card := by
        intro A hA B hB
        by_contra hlt
        push Not at hlt
        have hAF := (mem_filter.mp hA).2
        have hBF := (mem_filter.mp hB).2
        have hAc : A.card = k - 1 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
        have hBc : B.card = k - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
        have hinter_orig := hint _ hAF _ hBF
        have hcard_inter : (insert last (A.map e) ∩ insert last (B.map e)).card = (A ∩ B).card + 1 := by
          have heq_inter : insert last (A.map e) ∩ insert last (B.map e) = insert last ((A ∩ B).map e) := by
            ext z
            simp only [mem_inter, mem_insert, mem_map]
            constructor
            · rintro ⟨h1 | ⟨a, ha, rfl⟩, h2 | ⟨b, hb, heq⟩⟩
              · exact Or.inl h1
              · exact Or.inl h1
              · exact Or.inl h2
              · exact Or.inr ⟨a, ⟨ha, e.injective heq ▸ hb⟩, rfl⟩
            · rintro (rfl | ⟨a, ⟨ha, hb⟩, rfl⟩)
              · exact ⟨Or.inl rfl, Or.inl rfl⟩
              · exact ⟨Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨a, hb, rfl⟩⟩
          rw [heq_inter, card_insert_of_notMem (hlast_not_map (A ∩ B)), card_map]
        have hAB_exact : (A ∩ B).card = t - 1 := by omega
        have hunion_card : (A ∪ B).card = 2 * k - t - 1 := by
          have := card_union_add_card_inter A B
          omega
        have hnot_univ : A ∪ B ≠ univ := by
          intro h
          have := congrArg Finset.card h
          rw [hunion_card, card_univ, Fintype.card_fin] at this
          omega
        have hne_sdiff : ((univ : Finset (Fin n)) \ (A ∪ B)).Nonempty := by
          rw [nonempty_iff_ne_empty]
          intro h
          apply hnot_univ
          ext x
          simp only [mem_univ, iff_true]
          by_contra hx
          have : x ∈ (univ : Finset (Fin n)) \ (A ∪ B) := mem_sdiff.mpr ⟨mem_univ _, hx⟩
          rw [h] at this
          exact notMem_empty x this
        obtain ⟨x, hx⟩ := hne_sdiff
        have hxA : x ∉ A := fun h => (mem_sdiff.mp hx).2 (mem_union_left B h)
        have hxB : x ∉ B := fun h => (mem_sdiff.mp hx).2 (mem_union_right A h)
        have hx_notA' : e x ∉ insert last (A.map e) := by
          intro h
          rcases mem_insert.mp h with h | h
          · exact Fin.castSucc_ne_last x h
          · obtain ⟨y, hy, heq⟩ := mem_map.mp h; exact hxA (e.injective heq ▸ hy)
        have hshift := hsh _ hAF (e x) last (Fin.castSucc_lt_last x) hx_notA' (mem_insert_self last _)
        rw [erase_insert (hlast_not_map A)] at hshift
        have hcontra := hint _ hshift _ hBF
        have hsame : insert (e x) (A.map e) ∩ insert last (B.map e) = (A ∩ B).map e := by
          ext y
          simp only [mem_inter, mem_insert, mem_map]
          constructor
          · rintro ⟨h1 | ⟨a, ha, rfl⟩, h2 | ⟨b, hb, heq⟩⟩
            · exact (Fin.castSucc_ne_last x (h1.symm.trans h2)).elim
            · exact (hxB (e.injective (h1.symm.trans heq.symm) ▸ hb)).elim
            · exact (Fin.castSucc_ne_last a h2).elim
            · exact ⟨a, ⟨ha, e.injective heq ▸ hb⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
            exact ⟨Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨a, hb, rfl⟩⟩
        rw [hsame, card_map] at hcontra
        omega
      -- 5. Bound k * ℱ₁.card ≤ (k - t + 1) * (shadowFin (k - 1) ℱ₁).card
      have hbound1 : k * ℱ₁.card ≤ (k - t + 1) * (shadowFin (k - 1) ℱ₁).card := by
        by_cases hkt : k = t
        · have h1empty : ℱ₁ = ∅ := by
            ext A; simp only [notMem_empty, iff_false]
            intro hA
            have hAc : A.card = k - 1 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
            have hself := hint1 A hA A hA
            rw [inter_self, hAc] at hself
            omega
          simp [h1empty]
        · have hih1 := ih (k - 1) t ht (by omega) ℱ₁ (filter_subset _ _) hsh1 hint1
          have hcoef : k * (k - 1 - t + 1) ≤ (k - 1) * (k - t + 1) := by
            zify [show t ≤ k - 1 by omega, show 1 ≤ k by omega, show t ≤ k by omega]
            nlinarith
          have hpos : 0 < k - 1 := by omega
          apply Nat.le_of_mul_le_mul_left (c := k - 1) _ hpos
          calc (k - 1) * (k * ℱ₁.card)
              = k * ((k - 1) * ℱ₁.card) := by ring
            _ ≤ k * ((k - 1 - t + 1) * (shadowFin (k - 1) ℱ₁).card) :=
                Nat.mul_le_mul_left k hih1
            _ = k * (k - 1 - t + 1) * (shadowFin (k - 1) ℱ₁).card := by ring
            _ ≤ (k - 1) * (k - t + 1) * (shadowFin (k - 1) ℱ₁).card :=
                Nat.mul_le_mul_right _ hcoef
            _ = (k - 1) * ((k - t + 1) * (shadowFin (k - 1) ℱ₁).card) := by ring
      -- 6. Combine ℱ₀ and ℱ₁
      calc k * ℱ.card = k * ℱ₀.card + k * ℱ₁.card := by rw [hcard_split, Nat.mul_add]
        _ ≤ (k - t + 1) * (shadowFin k ℱ₀).card + (k - t + 1) * (shadowFin (k - 1) ℱ₁).card :=
            Nat.add_le_add hbound0 hbound1
        _ = (k - t + 1) * ((shadowFin k ℱ₀).card + (shadowFin (k - 1) ℱ₁).card) := by ring
        _ ≤ (k - t + 1) * (shadowFin k ℱ).card := Nat.mul_le_mul_left _ hshad_split

/-- **Katona's `t`-intersecting shadow theorem for up-shifted families** (order-reversed
from `katona_shadow_downshifted`). -/
theorem katona_shadow_upshifted {m k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ ⊆ (univ : Finset (Fin m)).powersetCard k)
    (hup : IsUpShifted ℱ) (hint : ∀ A ∈ ℱ, ∀ B ∈ ℱ, t ≤ (A ∩ B).card) :
    k * ℱ.card ≤ (k - t + 1) * (shadowFin k ℱ).card := by
  let rev : Fin m ↪ Fin m := Fin.revPerm.toEmbedding
  have hrev_lt : ∀ i j : Fin m, i < j → rev j < rev i := by
    intro i j hij
    exact Fin.rev_lt_rev.mpr hij
  let 𝒢 : Finset (Finset (Fin m)) := ℱ.image (Finset.map rev)
  have h𝒢_card : 𝒢.card = ℱ.card := card_image_of_injective ℱ (map_injective rev)
  have h𝒢_sub : 𝒢 ⊆ (univ : Finset (Fin m)).powersetCard k := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp (hℱ hA)).2]⟩
  have h𝒢_sh : IsDownShifted 𝒢 := by
    intro X hX i j hij hi hj
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    have hi' : rev i ∉ A := by
      intro h; exact hi (mem_map.mpr ⟨rev i, h, by simp [rev]⟩)
    have hj' : rev j ∈ A := by
      obtain ⟨x, hx, heq⟩ := mem_map.mp hj
      have hxe : x = rev j := by
        have := congrArg Fin.rev heq
        simpa [rev] using this
      exact hxe ▸ hx
    have hmem : insert (rev i) (A.erase (rev j)) ∈ ℱ :=
      hup A hA (rev j) (rev i) (hrev_lt i j hij) hj' hi'
    have heq : (insert (rev i) (A.erase (rev j))).map rev = insert i ((A.map rev).erase j) := by
      ext y
      simp only [mem_map, mem_insert, mem_erase]
      constructor
      · rintro ⟨z, rfl | ⟨hzj, hzA⟩, rfl⟩
        · exact Or.inl (by simp [rev])
        · refine Or.inr ⟨?_, z, hzA, rfl⟩
          intro h; apply hzj
          have := congrArg Fin.rev h
          simpa [rev] using this
      · rintro (h | ⟨hyj, z, hzA, rfl⟩)
        · exact ⟨rev i, Or.inl rfl, by simp [rev, h]⟩
        · exact ⟨z, Or.inr ⟨fun h => hyj (by rw [h]; simp [rev]), hzA⟩, rfl⟩
    exact mem_image.mpr ⟨insert (rev i) (A.erase (rev j)), hmem, heq⟩
  have h𝒢_int : ∀ X ∈ 𝒢, ∀ Y ∈ 𝒢, t ≤ (X ∩ Y).card := by
    intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
    rw [← map_inter, card_map]
    exact hint A hA B hB
  have hshad_eq : (shadowFin k 𝒢).card = (shadowFin k ℱ).card := by
    symm
    apply card_bij (fun B _ => B.map rev)
    · intro B hB
      obtain ⟨hBpc, A, hA, hBA⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_map, (mem_powersetCard.mp hBpc).2]⟩,
        A.map rev, mem_image.mpr ⟨A, hA, rfl⟩, map_subset_map.mpr hBA⟩
    · intro B₁ _ B₂ _ heq
      exact map_injective rev heq
    · intro C hC
      obtain ⟨hCpc, X, hX, hCX⟩ := mem_filter.mp hC
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have hCsub : C.map rev ⊆ A := by
        intro x hx
        obtain ⟨y, hyC, rfl⟩ := mem_map.mp hx
        obtain ⟨a, ha, heq⟩ := mem_map.mp (hCX hyC)
        have : rev y = a := by rw [← heq]; simp [rev]
        rwa [this]
      have hmap_inv : (C.map rev).map rev = C := by
        ext z
        simp only [mem_map]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [rev] using hw
        · intro hz; exact ⟨rev z, ⟨z, hz, rfl⟩, by simp [rev]⟩
      refine ⟨C.map rev, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_map, (mem_powersetCard.mp hCpc).2]⟩, A, hA, hCsub⟩, hmap_inv⟩
  rw [← h𝒢_card, ← hshad_eq]
  exact katona_shadow_downshifted m k t ht htk 𝒢 h𝒢_sub h𝒢_sh h𝒢_int

/- ## Part 2: General `r ≥ 3` Shifted `s = 2` Structure (Lemma B1, Fact 5, Lemma B4) -/

section S2AllRank

variable {r : ℕ}

/-- Escapes disjoint from a fixed escape `E`. -/
def partners (r : ℕ) (F : Finset (Finset (Fin (3 * r + 1)))) (E : Finset (Fin (3 * r + 1))) :
    Finset (Finset (Fin (3 * r + 1))) :=
  (escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))).filter (Disjoint E ·)

/-- Sets `M ⊆ Y \ E` of size `r - 1` present for vertex `1` (`insert 1 M ∈ F`). -/
def linkB (r : ℕ) (F : Finset (Finset (Fin (3 * r + 1)))) (E : Finset (Fin (3 * r + 1))) :
    Finset (Finset (Fin (3 * r + 1))) :=
  ((YOf (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1)) \ E).powersetCard (r - 1)).filter
    (fun M => insert (1 : Fin (3 * r + 1)) M ∈ F)

/-- Double holes `Q ∈ H_01` disjoint from `E`. -/
def deadQ (r : ℕ) (F : Finset (Finset (Fin (3 * r + 1)))) (E : Finset (Fin (3 * r + 1))) :
    Finset (Finset (Fin (3 * r + 1))) :=
  (holesAB r F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))).filter (Disjoint E ·)

private lemma fin_zero_val {r : ℕ} : ((0 : Fin (3 * r + 1)) : ℕ) = 0 := rfl

private lemma fin_one_val {r : ℕ} (hr : 1 ≤ r := by omega) : ((1 : Fin (3 * r + 1)) : ℕ) = 1 :=
  show (1 : ℕ) % (3 * r + 1) = 1 from Nat.mod_eq_of_lt (by omega)

/-- **Lemma B1 (all `r ≥ 2`)**: For a down-shifted `r`-uniform family `F` on `Fin (3*r + 1)`
with no 3-matching and any escape `E`, any two escapes `E₁, E₂` disjoint from `E` satisfy
`3 ≤ (E₁ ∩ E₂).card`. -/
theorem lemma_B1 (hr : 2 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1)))
    {E₁ E₂ : Finset (Fin (3 * r + 1))} (h₁ : E₁ ∈ partners r F E) (h₂ : E₂ ∈ partners r F E) :
    3 ≤ (E₁ ∩ E₂).card := by
  set a : Fin (3 * r + 1) := 0
  set b : Fin (3 * r + 1) := 1
  have ha0 : a.val = 0 := fin_zero_val
  have hb1 : b.val = 1 := fin_one_val
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  by_contra hlt
  push Not at hlt
  obtain ⟨hE₁_esc, hdE1⟩ := mem_filter.mp h₁
  obtain ⟨hE₂_esc, hdE2⟩ := mem_filter.mp h₂
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  obtain ⟨hE₁F, hE₁Y⟩ := mem_filter.mp hE₁_esc
  obtain ⟨hE₂F, hE₂Y⟩ := mem_filter.mp hE₂_esc
  have hE₁ne : E₁.Nonempty := by rw [← card_pos, rank E₁ hE₁F]; omega
  have hE₂ne : E₂.Nonempty := by rw [← card_pos, rank E₂ hE₂F]; omega
  -- Pick x ∈ E₁ and y ∈ E₂ covering E₁ ∩ E₂
  have hcover : ∃ x ∈ E₁, ∃ y ∈ E₂, E₁ ∩ E₂ ⊆ {x, y} := by
    have hc : (E₁ ∩ E₂).card ≤ 2 := by omega
    rcases (Nat.le_iff_lt_or_eq.mp hc) with hlt2 | h2
    · rcases (Nat.le_iff_lt_or_eq.mp (show (E₁ ∩ E₂).card ≤ 1 by omega)) with h0 | h1
      · obtain ⟨x, hx⟩ := hE₁ne
        obtain ⟨y, hy⟩ := hE₂ne
        have hempty : E₁ ∩ E₂ = ∅ := card_eq_zero.mp (by omega)
        exact ⟨x, hx, y, hy, by rw [hempty]; exact empty_subset _⟩
      · obtain ⟨u, hu⟩ := card_eq_one.mp h1
        have huI : u ∈ E₁ ∩ E₂ := hu ▸ mem_singleton_self u
        obtain ⟨y, hy⟩ := hE₂ne
        exact ⟨u, (mem_inter.mp huI).1, y, hy, by rw [hu]; exact singleton_subset_iff.mpr (mem_insert_self u _)⟩
    · obtain ⟨u, v, _, huv⟩ := card_eq_two.mp h2
      have huI : u ∈ E₁ ∩ E₂ := huv ▸ mem_insert_self u {v}
      have hvI : v ∈ E₁ ∩ E₂ := huv ▸ mem_insert_of_mem (mem_singleton_self v)
      exact ⟨u, (mem_inter.mp huI).1, v, (mem_inter.mp hvI).2, by rw [huv]⟩
  obtain ⟨x, hxE₁, y, hyE₂, hsub⟩ := hcover
  have ha_lt_x : a < x := by
    have hxY : x ∈ YOf a b := hE₁Y hxE₁
    have hxa : x ≠ a := fun h => notMem_YOf_left a b (h ▸ hxY)
    have hx0 : x.val ≠ 0 := fun h => hxa (Fin.ext (by omega))
    simp only [Fin.lt_def]; omega
  have hb_lt_y : b < y := by
    have hyY : y ∈ YOf a b := hE₂Y hyE₂
    have hya : y ≠ a := fun h => notMem_YOf_left a b (h ▸ hyY)
    have hyb : y ≠ b := fun h => notMem_YOf_right a b (h ▸ hyY)
    have h1 : y.val ≠ 0 := fun h => hya (Fin.ext (by omega))
    have h2 : y.val ≠ 1 := fun h => hyb (Fin.ext (by omega))
    simp only [Fin.lt_def]; omega
  have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
  have hbE : b ∉ E := fun h => notMem_YOf_right a b (hEY h)
  have haE₁ : a ∉ E₁ := fun h => notMem_YOf_left a b (hE₁Y h)
  have hbE₁ : b ∉ E₁ := fun h => notMem_YOf_right a b (hE₁Y h)
  have haE₂ : a ∉ E₂ := fun h => notMem_YOf_left a b (hE₂Y h)
  have hbE₂ : b ∉ E₂ := fun h => notMem_YOf_right a b (hE₂Y h)
  have h1' : insert a (E₁.erase x) ∈ F := hsh E₁ hE₁F a x ha_lt_x haE₁ hxE₁
  have h2' : insert b (E₂.erase y) ∈ F := hsh E₂ hE₂F b y hb_lt_y hbE₂ hyE₂
  have dE1' : Disjoint E (insert a (E₁.erase x)) :=
    disjoint_insert_right.mpr ⟨haE, hdE1.mono_right (erase_subset x E₁)⟩
  have dE2' : Disjoint E (insert b (E₂.erase y)) :=
    disjoint_insert_right.mpr ⟨hbE, hdE2.mono_right (erase_subset y E₂)⟩
  have d12' : Disjoint (insert a (E₁.erase x)) (insert b (E₂.erase y)) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, fun h => hbE₁ (mem_of_mem_erase h), ?_⟩
    · intro h
      rcases mem_insert.mp h with h | h
      · exact hab h
      · exact haE₂ (mem_of_mem_erase h)
    · rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨hzx, hzE₁⟩ := mem_erase.mp hz1
      obtain ⟨hzy, hzE₂⟩ := mem_erase.mp hz2
      have hzI : z ∈ ({x, y} : Finset (Fin (3 * r + 1))) := hsub (mem_inter.mpr ⟨hzE₁, hzE₂⟩)
      simp only [mem_insert, mem_singleton] at hzI
      rcases hzI with rfl | rfl
      · exact hzx rfl
      · exact hzy rfl
  have hEne : E.Nonempty := by rw [← card_pos, rank E hEF]; omega
  exact no_three F free hEF h1' h2' hEne (insert_nonempty _ _) dE1' dE2' d12'

/-- For a down-shifted `r`-uniform family `F` with no 3-matching and an escape `E`,
the link `linkB r F E` is pairwise intersecting. -/
theorem linkB_intersecting (hr : 2 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1)))
    {M₁ M₂ : Finset (Fin (3 * r + 1))} (h₁ : M₁ ∈ linkB r F E) (h₂ : M₂ ∈ linkB r F E) :
    1 ≤ (M₁ ∩ M₂).card := by
  set a : Fin (3 * r + 1) := 0
  set b : Fin (3 * r + 1) := 1
  have hab : a < b := by
    have ha0 : a.val = 0 := fin_zero_val
    have hb1 : b.val = 1 := fin_one_val
    simp only [Fin.lt_def]; omega
  by_contra hlt
  push Not at hlt
  have hdis : Disjoint M₁ M₂ := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  obtain ⟨hM₁W, h1F⟩ := mem_filter.mp h₁
  obtain ⟨hM₂W, h2F⟩ := mem_filter.mp h₂
  have hM₁sub : M₁ ⊆ YOf a b \ E := (mem_powersetCard.mp hM₁W).1
  have hM₂sub : M₂ ⊆ YOf a b \ E := (mem_powersetCard.mp hM₂W).1
  have haM₁ : a ∉ insert b M₁ := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact ne_of_lt hab h
    · exact notMem_YOf_left a b (sdiff_subset (hM₁sub h))
  have haF : insert a M₁ ∈ F := by
    have h := hsh _ h1F a b hab haM₁ (mem_insert_self b M₁)
    have hbM₁ : b ∉ M₁ := fun hm => notMem_YOf_right a b (sdiff_subset (hM₁sub hm))
    rwa [erase_insert hbM₁] at h
  have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
  have hbE : b ∉ E := fun h => notMem_YOf_right a b (hEY h)
  have haM₂ : a ∉ M₂ := fun h => notMem_YOf_left a b (sdiff_subset (hM₂sub h))
  have hbM₁ : b ∉ M₁ := fun h => notMem_YOf_right a b (sdiff_subset (hM₁sub h))
  have dE1 : Disjoint E (insert a M₁) :=
    disjoint_insert_right.mpr ⟨haE, disjoint_sdiff.mono_right hM₁sub⟩
  have dE2 : Disjoint E (insert b M₂) :=
    disjoint_insert_right.mpr ⟨hbE, disjoint_sdiff.mono_right hM₂sub⟩
  have d12 : Disjoint (insert a M₁) (insert b M₂) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, hbM₁, hdis⟩
    intro h
    rcases mem_insert.mp h with h | h
    · exact ne_of_lt hab h
    · exact haM₂ h
  have hEne : E.Nonempty := by rw [← card_pos, rank E hEF]; omega
  exact no_three F free hEF haF h2F hEne (insert_nonempty _ _) dE1 dE2 d12

/-- Helper: transport `Finset.map e` for an order embedding `e : Fin m ↪o Fin N`
preserving down-shiftedness and up-shiftedness. -/
private lemma pullback_downshifted {N m : ℕ} (e : Fin m ↪o Fin N) (W : Finset (Fin N))
    (hW : univ.map e.toEmbedding = W) (k : ℕ) (𝒢 : Finset (Finset (Fin N)))
    (h𝒢_sub : 𝒢 ⊆ W.powersetCard k)
    (h𝒢_sh : ∀ A ∈ 𝒢, ∀ x y : Fin N, x < y → x ∈ W → x ∉ A → y ∈ A → insert x (A.erase y) ∈ 𝒢) :
    let ℱ := ((univ : Finset (Fin m)).powersetCard k).filter (fun A => A.map e.toEmbedding ∈ 𝒢)
    ℱ.card = 𝒢.card ∧ IsDownShifted ℱ := by
  intro ℱ
  constructor
  · apply card_bij (fun A _ => A.map e.toEmbedding)
    · intro A hA; exact (mem_filter.mp hA).2
    · intro A₁ _ A₂ _ heq; exact map_injective e.toEmbedding heq
    · intro B hB
      obtain ⟨hBW, hBc⟩ := mem_powersetCard.mp (h𝒢_sub hB)
      rw [← hW] at hBW
      obtain ⟨A, _, rfl⟩ := subset_map_iff.mp hBW
      have hAc : A.card = k := by rwa [card_map] at hBc
      exact ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hAc⟩, hB⟩, rfl⟩
  · intro A hA i j hij hi hj
    obtain ⟨hApc, hAG⟩ := mem_filter.mp hA
    have hi' : e i ∉ A.map e.toEmbedding := by
      intro h; obtain ⟨x, hx, heq⟩ := mem_map.mp h; exact hi (e.injective heq ▸ hx)
    have hj' : e j ∈ A.map e.toEmbedding := mem_map.mpr ⟨j, hj, rfl⟩
    have heiW : e i ∈ W := hW ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have hmem := h𝒢_sh (A.map e.toEmbedding) hAG (e i) (e j) (e.lt_iff_lt.mpr hij) heiW hi' hj'
    have heq : (insert i (A.erase j)).map e.toEmbedding =
        insert (e i) ((A.map e.toEmbedding).erase (e j)) := by
      ext y
      simp only [mem_map, mem_insert, mem_erase]
      constructor
      · rintro ⟨z, rfl | ⟨hzj, hzA⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e.injective.ne hzj, z, hzA, rfl⟩
      · rintro (rfl | ⟨hyj, z, hzA, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨z, Or.inr ⟨fun h => hyj (congrArg e h), hzA⟩, rfl⟩
    have hcard : (insert i (A.erase j)).card = k := by
      have hinot : i ∉ A.erase j := fun h => hi (mem_of_mem_erase h)
      have hpos : 0 < A.card := card_pos.mpr ⟨j, hj⟩
      have hAc : A.card = k := (mem_powersetCard.mp hApc).2
      rw [card_insert_of_notMem hinot, card_erase_of_mem hj]
      omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, heq ▸ hmem⟩

/-- Complementing a down-shifted family of `k`-sets in `Fin m` produces an up-shifted family
of `(m - k)`-sets of the same cardinality. -/
private lemma compl_isUpShifted {m k : ℕ} (ℱ : Finset (Finset (Fin m)))
    (hℱ : ℱ ⊆ (univ : Finset (Fin m)).powersetCard k) (hsh : IsDownShifted ℱ) :
    let 𝒞 := ℱ.image (fun A => (univ : Finset (Fin m)) \ A)
    𝒞.card = ℱ.card ∧ 𝒞 ⊆ (univ : Finset (Fin m)).powersetCard (m - k) ∧ IsUpShifted 𝒞 := by
  intro 𝒞
  have hcard : 𝒞.card = ℱ.card := by
    apply card_image_of_injOn
    intro A _ B _ heq
    dsimp only at heq
    have h1 : (univ : Finset (Fin m)) \ ((univ : Finset (Fin m)) \ A) = A :=
      Finset.sdiff_sdiff_eq_self (subset_univ A)
    have h2 : (univ : Finset (Fin m)) \ ((univ : Finset (Fin m)) \ B) = B :=
      Finset.sdiff_sdiff_eq_self (subset_univ B)
    rw [← h1, heq, h2]
  have hsub : 𝒞 ⊆ (univ : Finset (Fin m)).powersetCard (m - k) := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin,
      (mem_powersetCard.mp (hℱ hA)).2]
  have hup : IsUpShifted 𝒞 := by
    intro X hX i j hij hi hj
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    have hiA : i ∉ A := (mem_sdiff.mp hi).2
    have hjA : j ∈ A := by
      by_contra h
      exact hj (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hmem : insert i (A.erase j) ∈ ℱ := hsh A hA i j hij hiA hjA
    have heq : (univ : Finset (Fin m)) \ insert i (A.erase j) =
        insert j (((univ : Finset (Fin m)) \ A).erase i) := by
      ext z
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or, not_and]
      constructor
      · rintro ⟨hzi, h2⟩
        by_cases hzj : z = j
        · exact Or.inl hzj
        · exact Or.inr ⟨hzi, h2 hzj⟩
      · rintro (rfl | ⟨hzi, hzA⟩)
        · exact ⟨ne_of_gt hij, fun h => (h rfl).elim⟩
        · exact ⟨hzi, fun _ => hzA⟩
    exact mem_image.mpr ⟨insert i (A.erase j), hmem, heq⟩
  exact ⟨hcard, hsub, hup⟩

/-- **Fact 5 (all `r ≥ 3`)**: For every escape `E`, `(r - 1) * α(E) ≤ (r - 2) * h_ab(E)`. -/
theorem fact5_shadow (hr : 3 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))) :
    (r - 1) * (partners r F E).card ≤ (r - 2) * (deadQ r F E).card := by
  classical
  set a : Fin (3 * r + 1) := 0
  set b : Fin (3 * r + 1) := 1
  have hab : a ≠ b := by
    have ha0 : a.val = 0 := fin_zero_val
    have hb1 : b.val = 1 := fin_one_val
    intro h; have := congrArg Fin.val h; omega
  set W := YOf a b \ E
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  have hWcard : W.card = 2 * r - 1 := by
    rw [card_sdiff_of_subset hEY, YOf_card rfl hab, rank E hEF]
    omega
  let e : Fin (2 * r - 1) ↪o Fin (3 * r + 1) := W.orderEmbOfFin hWcard
  have hWeq : univ.map e.toEmbedding = W := W.map_orderEmbOfFin_univ hWcard
  have hpart_sub : partners r F E ⊆ W.powersetCard r := by
    intro E' hE'
    obtain ⟨hE'esc, hdis⟩ := mem_filter.mp hE'
    obtain ⟨hE'F, hE'Y⟩ := mem_filter.mp hE'esc
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hE'Y, hdis.symm⟩, rank E' hE'F⟩
  have hpart_sh : ∀ A ∈ partners r F E, ∀ x y : Fin (3 * r + 1),
      x < y → x ∈ W → x ∉ A → y ∈ A → insert x (A.erase y) ∈ partners r F E := by
    intro A hA x y hxy hxW hxA hyA
    obtain ⟨hAesc, hdis⟩ := mem_filter.mp hA
    obtain ⟨hAF, hAY⟩ := mem_filter.mp hAesc
    have hnewF := hsh A hAF x y hxy hxA hyA
    have hxY : x ∈ YOf a b := (mem_sdiff.mp hxW).1
    have hxE : x ∉ E := (mem_sdiff.mp hxW).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hnewF, insert_subset hxY ((erase_subset y A).trans hAY)⟩,
      disjoint_insert_right.mpr ⟨hxE, hdis.mono_right (erase_subset y A)⟩⟩
  let ℱ := ((univ : Finset (Fin (2 * r - 1))).powersetCard r).filter
    (fun A => A.map e.toEmbedding ∈ partners r F E)
  obtain ⟨hℱ_card, hℱ_sh⟩ := pullback_downshifted e W hWeq r (partners r F E) hpart_sub hpart_sh
  let 𝒞 := ℱ.image (fun A => (univ : Finset (Fin (2 * r - 1))) \ A)
  obtain ⟨h𝒞_card, h𝒞_sub, h𝒞_up⟩ := compl_isUpShifted ℱ (filter_subset _ _) hℱ_sh
  have hsub_eq : 2 * r - 1 - r = r - 1 := by omega
  rw [hsub_eq] at h𝒞_sub
  -- 𝒞 is 2-intersecting because ℱ is 3-intersecting
  have h𝒞_int : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, 2 ≤ (X ∩ Y).card := by
    intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
    have hAB3 : 3 ≤ (A ∩ B).card := by
      have h := lemma_B1 (by omega) F rank hsh free hE (mem_filter.mp hA).2 (mem_filter.mp hB).2
      rwa [← map_inter, card_map] at h
    have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hBc : B.card = r := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    have hunion : (A ∪ B).card = 2 * r - (A ∩ B).card := by
      have := card_union_add_card_inter A B; omega
    have hinter : ((univ : Finset (Fin (2 * r - 1))) \ A) ∩ ((univ : Finset (Fin (2 * r - 1))) \ B) =
        (univ : Finset (Fin (2 * r - 1))) \ (A ∪ B) := by
      ext z; simp [not_or]
    rw [hinter, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hunion]
    omega
  have hkat := katona_shadow_upshifted (by decide : 1 ≤ 2) (by omega : 2 ≤ r - 1) 𝒞 h𝒞_sub h𝒞_up h𝒞_int
  rw [show r - 1 - 2 + 1 = r - 2 by omega, h𝒞_card, hℱ_card] at hkat
  -- Map shadowFin (r - 1) 𝒞 into deadQ r F E via Finset.map e
  have hshad_le : (shadowFin (r - 1) 𝒞).card ≤ (deadQ r F E).card := by
    apply card_le_card_of_injOn (Finset.map e.toEmbedding)
    · intro Q hQ
      obtain ⟨hQpc, X, hX, hQX⟩ := mem_filter.mp (mem_coe.mp hQ)
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have hA_part := (mem_filter.mp hA).2
      obtain ⟨hA_esc, hdisEA⟩ := mem_filter.mp hA_part
      obtain ⟨hAF, hAY⟩ := mem_filter.mp hA_esc
      have hQsubW : Q.map e.toEmbedding ⊆ W := hWeq ▸ map_subset_map.mpr (subset_univ Q)
      have hQsubY : Q.map e.toEmbedding ⊆ YOf a b := hQsubW.trans sdiff_subset
      have hQdisE : Disjoint E (Q.map e.toEmbedding) := disjoint_sdiff.mono_right hQsubW
      have hQdisA : Disjoint (A.map e.toEmbedding) (Q.map e.toEmbedding) := by
        rw [disjoint_map]
        rw [disjoint_left]
        intro z hzA hzQ
        exact (mem_sdiff.mp (hQX hzQ)).2 hzA
      have hQc : (Q.map e.toEmbedding).card = r - 2 := by
        rw [card_map, (mem_powersetCard.mp hQpc).2]; omega
      have hnotF : insert a (insert b (Q.map e.toEmbedding)) ∉ F := by
        intro hQF
        have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
        have hbE : b ∉ E := fun h => notMem_YOf_right a b (hEY h)
        have haA : a ∉ A.map e.toEmbedding := fun h => notMem_YOf_left a b (hAY h)
        have hbA : b ∉ A.map e.toEmbedding := fun h => notMem_YOf_right a b (hAY h)
        have hEne : E.Nonempty := by rw [← card_pos, rank E hEF]; omega
        have hAne : (A.map e.toEmbedding).Nonempty := by rw [← card_pos, rank _ hAF]; omega
        exact no_three F free hEF hAF hQF hEne hAne hdisEA
          (disjoint_insert_right.mpr ⟨haE, disjoint_insert_right.mpr ⟨hbE, hQdisE⟩⟩)
          (disjoint_insert_right.mpr ⟨haA, disjoint_insert_right.mpr ⟨hbA, hQdisA⟩⟩)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hQsubY, hQc⟩, hnotF⟩, hQdisE⟩)
    · intro Q₁ _ Q₂ _ heq
      exact map_injective e.toEmbedding heq
  exact hkat.trans (Nat.mul_le_mul_left (r - 2) hshad_le)

/-- **Lemma B4 (part 1, all `r ≥ 3`)**: `r * α(E) ≤ (r - 2) * |𝒫_2(E)|`. -/
theorem lemma_B4_alpha (hr : 3 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))) :
    r * (partners r F E).card ≤ (r - 2) * (linkB r F E).card := by
  classical
  set a : Fin (3 * r + 1) := 0
  set b : Fin (3 * r + 1) := 1
  have ha0 : a.val = 0 := fin_zero_val
  have hb1 : b.val = 1 := fin_one_val
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  set W := YOf a b \ E
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  have hWcard : W.card = 2 * r - 1 := by
    rw [card_sdiff_of_subset hEY, YOf_card rfl hab, rank E hEF]
    omega
  let e : Fin (2 * r - 1) ↪o Fin (3 * r + 1) := W.orderEmbOfFin hWcard
  have hWeq : univ.map e.toEmbedding = W := W.map_orderEmbOfFin_univ hWcard
  have hpart_sub : partners r F E ⊆ W.powersetCard r := by
    intro E' hE'
    obtain ⟨hE'esc, hdis⟩ := mem_filter.mp hE'
    obtain ⟨hE'F, hE'Y⟩ := mem_filter.mp hE'esc
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hE'Y, hdis.symm⟩, rank E' hE'F⟩
  have hpart_sh : ∀ A ∈ partners r F E, ∀ x y : Fin (3 * r + 1),
      x < y → x ∈ W → x ∉ A → y ∈ A → insert x (A.erase y) ∈ partners r F E := by
    intro A hA x y hxy hxW hxA hyA
    obtain ⟨hAesc, hdis⟩ := mem_filter.mp hA
    obtain ⟨hAF, hAY⟩ := mem_filter.mp hAesc
    have hnewF := hsh A hAF x y hxy hxA hyA
    have hxY : x ∈ YOf a b := (mem_sdiff.mp hxW).1
    have hxE : x ∉ E := (mem_sdiff.mp hxW).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hnewF, insert_subset hxY ((erase_subset y A).trans hAY)⟩,
      disjoint_insert_right.mpr ⟨hxE, hdis.mono_right (erase_subset y A)⟩⟩
  let ℱ := ((univ : Finset (Fin (2 * r - 1))).powersetCard r).filter
    (fun A => A.map e.toEmbedding ∈ partners r F E)
  obtain ⟨hℱ_card, hℱ_sh⟩ := pullback_downshifted e W hWeq r (partners r F E) hpart_sub hpart_sh
  have hℱ_int : ∀ A ∈ ℱ, ∀ B ∈ ℱ, 3 ≤ (A ∩ B).card := by
    intro A hA B hB
    have h := lemma_B1 (by omega) F rank hsh free hE (mem_filter.mp hA).2 (mem_filter.mp hB).2
    rwa [← map_inter, card_map] at h
  have hkat := katona_shadow_downshifted (2 * r - 1) r 3 (by decide) hr ℱ (filter_subset _ _) hℱ_sh hℱ_int
  rw [show r - 3 + 1 = r - 2 by omega, hℱ_card] at hkat
  have hshad_le : (shadowFin r ℱ).card ≤ (linkB r F E).card := by
    apply card_le_card_of_injOn (Finset.map e.toEmbedding)
    · intro M hM
      obtain ⟨hMpc, A, hA, hMA⟩ := mem_filter.mp (mem_coe.mp hM)
      have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      have hMc : M.card = r - 1 := (mem_powersetCard.mp hMpc).2
      have hdiff : (A \ M).card = 1 := by rw [card_sdiff_of_subset hMA, hAc, hMc]; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
      have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
      have hMeq : M = A.erase x := by
        ext z
        simp only [mem_erase]
        constructor
        · intro hzM
          refine ⟨fun h => (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2 (h ▸ hzM), hMA hzM⟩
        · rintro ⟨hzx, hzA⟩
          by_contra hzM
          have : z ∈ A \ M := mem_sdiff.mpr ⟨hzA, hzM⟩
          rw [hx, mem_singleton] at this
          exact hzx this
      have hAF : A.map e.toEmbedding ∈ F := (mem_filter.mp (mem_filter.mp (mem_filter.mp hA).2).1).1
      have hAY : A.map e.toEmbedding ⊆ YOf a b := (mem_filter.mp (mem_filter.mp (mem_filter.mp hA).2).1).2
      have hexA : e x ∈ A.map e.toEmbedding := mem_map.mpr ⟨x, hxA, rfl⟩
      have hexY : e x ∈ YOf a b := hAY hexA
      have hb_lt : b < e x := by
        have h1 : (e x).val ≠ 0 := fun h => notMem_YOf_left a b (Fin.ext (by omega : (e x).val = a.val) ▸ hexY)
        have h2 : (e x).val ≠ 1 := fun h => notMem_YOf_right a b (Fin.ext (by omega : (e x).val = b.val) ▸ hexY)
        simp only [Fin.lt_def]; omega
      have hbA : b ∉ A.map e.toEmbedding := fun h => notMem_YOf_right a b (hAY h)
      have h1F := hsh _ hAF b (e x) hb_lt hbA hexA
      have her_map : (A.map e.toEmbedding).erase (e x) = M.map e.toEmbedding := by
        rw [hMeq]
        ext y
        simp only [mem_erase, mem_map]
        constructor
        · rintro ⟨hyx, z, hzA, rfl⟩
          exact ⟨z, ⟨fun h => hyx (congrArg e h), hzA⟩, rfl⟩
        · rintro ⟨z, ⟨hzx, hzA⟩, rfl⟩
          exact ⟨e.injective.ne hzx, z, hzA, rfl⟩
      rw [her_map] at h1F
      have hMsubW : M.map e.toEmbedding ⊆ W := hWeq ▸ map_subset_map.mpr (subset_univ M)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hMsubW, by rw [card_map, hMc]⟩, h1F⟩)
    · intro M₁ _ M₂ _ heq
      exact map_injective e.toEmbedding heq
  exact hkat.trans (Nat.mul_le_mul_left (r - 2) hshad_le)

/-- **Lemma B4 (part 2, all `r ≥ 2`)**: `|𝒫_2(E)| ≤ (r - 1) * ε'(E)`. -/
theorem lemma_B4_eps (hr : 2 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))) :
    (linkB r F E).card ≤ (r - 1) * epsPrime r F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1)) E := by
  classical
  set a : Fin (3 * r + 1) := 0
  set b : Fin (3 * r + 1) := 1
  have hab : a ≠ b := by
    have ha0 : a.val = 0 := fin_zero_val
    have hb1 : b.val = 1 := fin_one_val
    intro h; have := congrArg Fin.val h; omega
  set W := YOf a b \ E
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  have hWcard : W.card = 2 * r - 1 := by
    rw [card_sdiff_of_subset hEY, YOf_card rfl hab, rank E hEF]
    omega
  let e : Fin (2 * r - 1) ↪o Fin (3 * r + 1) := W.orderEmbOfFin hWcard
  have hWeq : univ.map e.toEmbedding = W := W.map_orderEmbOfFin_univ hWcard
  have hlink_sh : ∀ A ∈ linkB r F E, ∀ x y : Fin (3 * r + 1),
      x < y → x ∈ W → x ∉ A → y ∈ A → insert x (A.erase y) ∈ linkB r F E := by
    intro A hA x y hxy hxW hxA hyA
    obtain ⟨hApc, hbAF⟩ := mem_filter.mp hA
    have hxY : x ∈ YOf a b := (mem_sdiff.mp hxW).1
    have hxb : x ≠ b := fun h => notMem_YOf_right a b (h ▸ hxY)
    have hyb : y ≠ b := fun h => notMem_YOf_right a b (sdiff_subset ((mem_powersetCard.mp hApc).1 (h ▸ hyA)))
    have hx_not : x ∉ insert b A := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hxb h
      · exact hxA h
    have hy_in : y ∈ insert b A := mem_insert_of_mem hyA
    have hnewF := hsh _ hbAF x y hxy hx_not hy_in
    have heq : insert x ((insert b A).erase y) = insert b (insert x (A.erase y)) := by
      rw [erase_insert_of_ne hyb.symm, insert_comm]
    rw [heq] at hnewF
    have hcard : (insert x (A.erase y)).card = r - 1 := by
      have hxnot : x ∉ A.erase y := fun h => hxA (mem_of_mem_erase h)
      have hpos : 0 < A.card := card_pos.mpr ⟨y, hyA⟩
      rw [card_insert_of_notMem hxnot, card_erase_of_mem hyA, (mem_powersetCard.mp hApc).2]
      omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hxW ((erase_subset y A).trans (mem_powersetCard.mp hApc).1), hcard⟩, hnewF⟩
  let ℱ := ((univ : Finset (Fin (2 * r - 1))).powersetCard (r - 1)).filter
    (fun A => A.map e.toEmbedding ∈ linkB r F E)
  obtain ⟨hℱ_card, hℱ_sh⟩ := pullback_downshifted e W hWeq (r - 1) (linkB r F E) (filter_subset _ _) hlink_sh
  let 𝒞 := ℱ.image (fun A => (univ : Finset (Fin (2 * r - 1))) \ A)
  obtain ⟨h𝒞_card, h𝒞_sub, h𝒞_up⟩ := compl_isUpShifted ℱ (filter_subset _ _) hℱ_sh
  have hsub_eq : 2 * r - 1 - (r - 1) = r := by omega
  rw [hsub_eq] at h𝒞_sub
  -- 𝒞 is 2-intersecting because ℱ is 1-intersecting
  have h𝒞_int : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, 2 ≤ (X ∩ Y).card := by
    intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
    have hAB1 : 1 ≤ (A ∩ B).card := by
      have h := linkB_intersecting hr F rank hsh free hE (mem_filter.mp hA).2 (mem_filter.mp hB).2
      rwa [← map_inter, card_map] at h
    have hAc : A.card = r - 1 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hBc : B.card = r - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    have hunion : (A ∪ B).card = 2 * (r - 1) - (A ∩ B).card := by
      have := card_union_add_card_inter A B; omega
    have hinter : ((univ : Finset (Fin (2 * r - 1))) \ A) ∩ ((univ : Finset (Fin (2 * r - 1))) \ B) =
        (univ : Finset (Fin (2 * r - 1))) \ (A ∪ B) := by
      ext z; simp [not_or]
    rw [hinter, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hunion]
    omega
  have hkat := katona_shadow_upshifted (by decide : 1 ≤ 2) hr 𝒞 h𝒞_sub h𝒞_up h𝒞_int
  rw [show r - 2 + 1 = r - 1 by omega, h𝒞_card, hℱ_card] at hkat
  -- Map shadowFin r 𝒞 into HaW = (W.powersetCard (r - 1)).filter (fun M => insert a M ∉ F)
  set HaW := (W.powersetCard (r - 1)).filter (fun M => insert a M ∉ F)
  have hshad_le : (shadowFin r 𝒞).card ≤ HaW.card := by
    apply card_le_card_of_injOn (Finset.map e.toEmbedding)
    · intro M hM
      obtain ⟨hMpc, X, hX, hMX⟩ := mem_filter.mp (mem_coe.mp hM)
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have hA_link := (mem_filter.mp hA).2
      have hMsubW : M.map e.toEmbedding ⊆ W := hWeq ▸ map_subset_map.mpr (subset_univ M)
      have hMdisA : Disjoint (A.map e.toEmbedding) (M.map e.toEmbedding) := by
        rw [disjoint_map, disjoint_left]
        intro z hzA hzM
        exact (mem_sdiff.mp (hMX hzM)).2 hzA
      have hMc : (M.map e.toEmbedding).card = r - 1 := by
        rw [card_map, (mem_powersetCard.mp hMpc).2]
      have hNsub := link_neighbors_subset_holesA hr F rank free hab hE
      exact mem_coe.mpr (hNsub (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hMsubW, hMc⟩,
        A.map e.toEmbedding, hA_link, hMdisA⟩))
    · intro M₁ _ M₂ _ heq
      exact map_injective e.toEmbedding heq
  have hr_le : r * (linkB r F E).card ≤ (r - 1) * HaW.card :=
    hkat.trans (Nat.mul_le_mul_left (r - 1) hshad_le)
  -- Express epsPrime = HaW.card - (linkB r F E).card
  set HbW := (W.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)
  have hsplitB : (linkB r F E).card + HbW.card = (2 * r - 1).choose (r - 1) := by
    change ((W.powersetCard (r - 1)).filter (fun M => insert b M ∈ F)).card +
      ((W.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)).card = _
    rw [card_filter_add_card_filter_not, card_powersetCard, hWcard]
  have hha : haCount r F a b E = HaW.card := by
    unfold haCount holesA; rw [filter_holes_eq_sdiff]
  have hhb : hbCount r F a b E = HbW.card := by
    unfold hbCount holesB; rw [filter_holes_eq_sdiff]
  have heps : epsPrime r F a b E = HaW.card - (linkB r F E).card := by
    unfold epsPrime
    rw [hha, hhb, ← hsplitB]
    omega
  have hle_Ha : (linkB r F E).card ≤ HaW.card := by
    have h := epsPrime_nonneg hr rfl F rank free hab hE
    rw [hha, hhb] at h
    omega
  rw [heps, Nat.mul_sub_left_distrib]
  have hr_eq : r * (linkB r F E).card = (r - 1) * (linkB r F E).card + (linkB r F E).card := by
    rw [← Nat.add_one_mul, show r - 1 + 1 = r by omega]
  omega

/-- **Lemma B4 (combined, all `r ≥ 3`)**: `r * α(E) ≤ (r - 1) * (r - 2) * ε'(E)`. -/
theorem lemma_B4 (hr : 3 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r + 1))}
    (hE : E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))) :
    r * (partners r F E).card ≤
      (r - 1) * (r - 2) * epsPrime r F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1)) E := by
  have h1 := lemma_B4_alpha hr F rank hsh free hE
  have h2 := lemma_B4_eps (by omega) F rank hsh free hE
  calc r * (partners r F E).card
      ≤ (r - 2) * (linkB r F E).card := h1
    _ ≤ (r - 2) * ((r - 1) * epsPrime r F 0 1 E) :=
        Nat.mul_le_mul_left (r - 2) h2
    _ = (r - 1) * (r - 2) * epsPrime r F 0 1 E := by ring

/-- Double counting `∑_{E ∈ 𝒜} h_ab(E) ≤ C(2*r + 1, r) * |H_ab|`. -/
theorem sum_deadQ_le (hr : 2 ≤ r) (F : Finset (Finset (Fin (3 * r + 1))))
    (rank : ∀ X ∈ F, X.card = r) :
    ∑ E ∈ escapes F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1)), (deadQ r F E).card ≤
      (2 * r + 1).choose r *
        (holesAB r F (0 : Fin (3 * r + 1)) (1 : Fin (3 * r + 1))).card := by
  classical
  set a : Fin (3 * r + 1) := 0
  set b : Fin (3 * r + 1) := 1
  have hab : a ≠ b := by
    have ha0 : a.val = 0 := fin_zero_val
    have hb1 : b.val = 1 := fin_one_val
    intro h; have := congrArg Fin.val h; omega
  set 𝒜 := escapes F a b
  set Hab := holesAB r F a b
  have hswap : ∑ E ∈ 𝒜, (deadQ r F E).card =
      ∑ Q ∈ Hab, (𝒜.filter (fun E => Disjoint E Q)).card := by
    unfold deadQ
    simp_rw [card_filter]
    rw [sum_comm]
  rw [hswap]
  calc ∑ Q ∈ Hab, (𝒜.filter (fun E => Disjoint E Q)).card
      ≤ ∑ _Q ∈ Hab, (2 * r + 1).choose r := by
        apply sum_le_sum
        intro Q hQ
        obtain ⟨hQpc, _⟩ := mem_filter.mp hQ
        obtain ⟨hQY, hQc⟩ := mem_powersetCard.mp hQpc
        have hsub : 𝒜.filter (fun E => Disjoint E Q) ⊆ (YOf a b \ Q).powersetCard r := by
          intro E hE
          obtain ⟨hEesc, hdis⟩ := mem_filter.mp hE
          obtain ⟨hEF, hEY⟩ := mem_filter.mp hEesc
          exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hEY, hdis⟩, rank E hEF⟩
        have hYQ : (YOf a b \ Q).card = 2 * r + 1 := by
          rw [card_sdiff_of_subset hQY, YOf_card rfl hab, hQc]; omega
        exact (card_le_card hsub).trans (by rw [card_powersetCard, hYQ])
    _ = (2 * r + 1).choose r * Hab.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Helper: shifting reduction to down-shifted families on `Fin (3*r + 1)`. -/
private theorem to_shifted_star (r : ℕ) (hr : 2 ≤ r)
    (hbound : ∀ F : Finset (Finset (Fin (3 * r + 1))),
      (∀ X ∈ F, X.card = r) → IsDownShifted F → ¬ F.HasHypergraphMatching 3 →
      F.card ≤ (3 * r + 1).choose r - (3 * r - 1).choose r) :
    Erdos1020.f (3 * r + 1) r 3 = (3 * r + 1).choose r - (3 * r - 1).choose r := by
  apply le_antisymm
  · apply R2SupportW3.Shifting.f_le_forall
    intro F hF hfree
    have rank : ∀ X ∈ F, X.card = r := fun X hX => (mem_powersetCard.mp (hF hX)).2
    obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
      R2SupportW3.Shifting.exists_shifted r 3 F rank hfree
    have hsh : IsDownShifted G := by
      intro E hE i j hij hi hj
      have hmem := R2SupportW3.Shifting.shifted_mem G hGs E hE i j hij hi hj
      have heq : (E ∪ {i}) \ {j} = insert i (E.erase j) := by
        have hne : i ≠ j := ne_of_lt hij
        ext x
        simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
        constructor
        · rintro ⟨hx | rfl, hxj⟩
          · exact Or.inr ⟨hxj, hx⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hxj, hx⟩)
          · exact ⟨Or.inr rfl, hne⟩
          · exact ⟨Or.inl hx, hxj⟩
      rwa [← heq]
    rw [← hGc]
    exact hbound G hGr hsh hGM
  · have hlow := R2SupportW3.part2 (3 * r + 1) r 3 (by omega) (by omega)
    rwa [show 3 * r + 1 - 3 + 1 = 3 * r - 1 by omega] at hlow

/- ## Part 3: Unconditional 1-Line Proof at `r = 3` and 2-Line Proof at `r = 4` -/

/-- **Exact `s = 2, r = 3` Erdős Matching Conjecture** (1-line proof via Lemma B4:
`3 * α(E) ≤ 2 * ε'(E)` ⟹ `2 * dp ≤ ∑ ε'(E)`): `Erdos1020.f 10 3 3 = 64`. -/
theorem s2_rank_three : Erdos1020.f 10 3 3 = 64 := by
  have hmain : Erdos1020.f (3 * 3 + 1) 3 3 = (3 * 3 + 1).choose 3 - (3 * 3 - 1).choose 3 := by
    apply to_shifted_star 3 (by decide)
    intro F rank hsh free
    let a : Fin 10 := 0
    let b : Fin 10 := 1
    have hab : a ≠ b := by decide
    have hI2 := identity_I2_nat (r := 3) (by decide) rfl F rank free hab
    set 𝒜 := escapes F a b
    have hdp : 2 * dp 𝒜 = ∑ E ∈ 𝒜, (partners 3 F E).card := by
      have hne : ∀ E ∈ 𝒜, E.Nonempty := fun E hE => by
        rw [← card_pos, rank E (mem_filter.mp hE).1]; decide
      rw [← dp2_eq_two_mul_dp 𝒜 hne, dp2_eq_sum]
      rfl
    have hB4 : 3 * (2 * dp 𝒜) ≤ 2 * ∑ E ∈ 𝒜, epsPrime 3 F a b E := by
      rw [hdp, mul_sum, mul_sum]
      exact sum_le_sum (fun E hE => lemma_B4 (r := 3) le_rfl F rank hsh free hE)
    have hC : (2 * 3 - 1).choose (3 - 1) = 10 := by decide
    rw [hC] at hI2
    omega
  have hstar : (3 * 3 + 1).choose 3 - (3 * 3 - 1).choose 3 = 64 := by decide
  simpa [hstar] using hmain

/-- **Exact `s = 2, r = 4` Erdős Matching Conjecture** (2-line elementary proof via
Fact 5 `p_D ≥ (5/2) p_2` + Lemma B4 `p_T ≥ (2/3) p_2` ⟹ `(13/12) p_2 ≥ p_2`):
`Erdos1020.f 13 4 3 = 13.choose 4 - 11.choose 4 = 385`. -/
theorem s2_rank_four : Erdos1020.f 13 4 3 = 385 := by
  have hmain : Erdos1020.f (3 * 4 + 1) 4 3 = (3 * 4 + 1).choose 4 - (3 * 4 - 1).choose 4 := by
    apply to_shifted_star 4 (by decide)
    intro F rank hsh free
    let a : Fin 13 := 0
    let b : Fin 13 := 1
    have hab : a ≠ b := by decide
    have hI2 := identity_I2_nat (r := 4) (by decide) rfl F rank free hab
    set 𝒜 := escapes F a b
    have hdp : 2 * dp 𝒜 = ∑ E ∈ 𝒜, (partners 4 F E).card := by
      have hne : ∀ E ∈ 𝒜, E.Nonempty := fun E hE => by
        rw [← card_pos, rank E (mem_filter.mp hE).1]; decide
      rw [← dp2_eq_two_mul_dp 𝒜 hne, dp2_eq_sum]
      rfl
    -- Line 1 (Fact 5): 3 * (2 * dp) ≤ 2 * ∑ h_ab(E) ≤ 2 * 126 * |H_ab| = 252 * |H_ab|,
    -- i.e. 5 * (2 * dp) ≤ 12 * (35 * |H_ab|)
    have hF5 : 3 * (2 * dp 𝒜) ≤ 2 * (126 * (holesAB 4 F a b).card) := by
      have h1 : 3 * (2 * dp 𝒜) ≤ 2 * ∑ E ∈ 𝒜, (deadQ 4 F E).card := by
        rw [hdp, mul_sum, mul_sum]
        exact sum_le_sum (fun E hE => fact5_shadow (r := 4) (by decide) F rank hsh free hE)
      have h2 : ∑ E ∈ 𝒜, (deadQ 4 F E).card ≤ 126 * (holesAB 4 F a b).card := by
        have := sum_deadQ_le (r := 4) (by decide) F rank
        have hc : (2 * 4 + 1).choose 4 = 126 := by decide
        simpa [hc] using this
      omega
    -- Line 2 (Lemma B4): 4 * (2 * dp) ≤ 6 * ∑ ε'(E), i.e. 8 * (2 * dp) ≤ 12 * ∑ ε'(E)
    have hB4 : 4 * (2 * dp 𝒜) ≤ 6 * ∑ E ∈ 𝒜, epsPrime 4 F a b E := by
      rw [hdp, mul_sum, mul_sum]
      exact sum_le_sum (fun E hE => lemma_B4 (r := 4) (by decide) F rank hsh free hE)
    -- Combine: (5 + 8) * (2 * dp) ≤ 12 * (35 * |H_ab| + ∑ ε'(E)), so 2 * dp ≤ 35 * |H_ab| + ∑ ε'(E)
    have hC : (2 * 4 - 1).choose (4 - 1) = 35 := by decide
    rw [hC] at hI2
    omega
  have hstar : (3 * 4 + 1).choose 4 - (3 * 4 - 1).choose 4 = 385 := by decide
  simpa [hstar] using hmain

end S2AllRank

end Erdos1020.Neon.StarUpgradesLean

private theorem erdos_r4_k3_all_n (n : ℕ) (hn : 13 ≤ n) :
    Erdos1020.f n 4 3 ≤ n.choose 4 - (n - 2).choose 4 := by
  have h10 : Erdos1020.f 10 (2 + 1) 3 + (10 - (3 - 1)).choose (2 + 1) ≤ (10 : ℕ).choose (2 + 1) := by
    have h := Erdos1020.Neon.StarUpgradesLean.s2_rank_three
    rw [show (2 + 1 : ℕ) = 3 from rfl, show (10 - (3 - 1) : ℕ) = 8 from rfl, h]; decide
  have h13 : Erdos1020.f 13 (3 + 1) 3 + (13 - (3 - 1)).choose (3 + 1) ≤ (13 : ℕ).choose (3 + 1) := by
    have h := Erdos1020.Neon.StarUpgradesLean.s2_rank_four
    rw [show (3 + 1 : ℕ) = 4 from rfl, show (13 - (3 - 1) : ℕ) = 11 from rfl, h]; decide
  have hres := R2SupportW3.Shifting.f_of_support 4 3 n
    (fun L hL hLsh hLM =>
      R2SupportW3.Shifting.support_step (n := n) 3 3 (by omega) 10 13 (by omega) (by omega)
        (R2SupportW3.Shifting.support_step (n := n) 3 2 (by omega) 8 10 (by omega) (by omega)
          (R2SupportW3.Shifting.support_two 3 (by omega)) h10)
        h13 n hn le_rfl L hL hLsh hLM)
    (by omega) (by omega)
  simpa [show n - 3 + 1 = n - 2 by omega] using hres

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn1 hn2
  exact (erdos_r4_k3_all_n n (by omega)).trans (le_max_right _ _)
