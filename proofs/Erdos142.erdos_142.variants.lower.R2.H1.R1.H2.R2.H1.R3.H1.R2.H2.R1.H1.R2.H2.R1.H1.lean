import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1
-- Credit: @cristian-frunze
--
-- Finite transfer with block coordinates. Take the shifts d = 1 + g + q * j with g in G and
-- j < Q / q: they are distinct, lie in [1, Q] and have (d - 1) % q in G. Since d <= Q <= P, the
-- block index (x + d) / P is x / P or x / P + 1. For s in S the screening condition therefore sends
-- every pair x, x + d of progression starts with x modeled to an unmodeled start x + d, so the
-- count is at most twice the number of unmodeled starts. For the other s the pairs x < x + d over
-- all these shifts are distinct increasing pairs, at most half of card (T s) ^ 2, and the budget
-- gives one shift by averaging.

namespace E142BlockGap

open Finset

/-- Starts of the 3-term progressions of step `s` in `A`. -/
abbrev T3 (A : Finset ℕ) (s : ℕ) : Finset ℕ := A.filter fun x => x+s∈A ∧ x+2*s∈A

/-- Increasing pairs of `U` are at most half of all ordered pairs. -/
lemma two_lt_pairs (U : Finset ℕ) :
    2 * ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ U.card ^ 2 := by
  set Q := (U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2) with hQ
  have hQm : ∀ p, p ∈ Q ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 := by
    intro p
    rw [hQ, Finset.mem_filter, Finset.mem_product]
  have hd : Disjoint Q (Q.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := ((hQm _).mp hx1).2
    have h2 := ((hQm _).mp hp).2
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hsub : Q ∪ Q.image Prod.swap ⊆ U ×ˢ U := by
    intro x hx
    rw [Finset.mem_product]
    rcases Finset.mem_union.mp hx with h | h
    · exact ((hQm _).mp h).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      have h1 := ((hQm _).mp hp).1
      exact ⟨h1.2, h1.1⟩
  calc 2 * Q.card = Q.card + (Q.image Prod.swap).card := by
        rw [Finset.card_image_of_injective _ Prod.swap_injective]; ring
    _ = (Q ∪ Q.image Prod.swap).card := (Finset.card_union_of_disjoint hd).symm
    _ ≤ (U ×ˢ U).card := Finset.card_le_card hsub
    _ = U.card ^ 2 := by rw [Finset.card_product, sq]

/-- Over an injective family of positive shifts, the pairs `x, x + dd i` of `U` are increasing
pairs, each counted once. -/
lemma shift_pairs (U : Finset ℕ) (I : Finset (ℕ × ℕ)) (dd : ℕ × ℕ → ℕ)
    (hinj : Set.InjOn dd (I : Set (ℕ × ℕ))) (hpos : ∀ i ∈ I, 0 < dd i) :
    2 * ∑ i ∈ I, (U.filter (fun x => x + dd i ∈ U)).card ≤ U.card ^ 2 := by
  refine le_trans ?_ (two_lt_pairs U)
  apply Nat.mul_le_mul_left
  have hsig := Finset.card_sigma I (fun i => U.filter (fun x => x + dd i ∈ U))
  rw [← hsig]
  apply Finset.card_le_card_of_injOn (fun z : (Σ _ : ℕ × ℕ, ℕ) => (z.2, z.2 + dd z.1))
  · intro z hz
    have hz1 := Finset.mem_sigma.mp hz
    have hz2 := Finset.mem_filter.mp hz1.2
    have hp := hpos z.1 hz1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz2.1, hz2.2⟩, by simp only; omega⟩
  · intro z hz z' hz' h
    have hz1 := Finset.mem_sigma.mp hz
    have hz1' := Finset.mem_sigma.mp hz'
    simp only [Prod.mk.injEq] at h
    have h2 : dd z.1 = dd z'.1 := by omega
    have h1 := hinj hz1.1 hz1'.1 h2
    obtain ⟨a, x⟩ := z
    obtain ⟨a', x'⟩ := z'
    simp only at h1 h
    subst h1
    obtain ⟨hx, -⟩ := h
    subst hx
    rfl

/-- A shift of size at most the block length moves a point by at most one block. -/
lemma block_step {x d P : ℕ} (hP : 0 < P) (hd : d ≤ P) :
    (x + d) / P = x / P ∨ (x + d) / P = x / P + 1 := by
  have h1 := Nat.div_add_mod x P
  have h2 := Nat.mod_lt x hP
  have e1 : x / P * P = P * (x / P) := Nat.mul_comm _ _
  have e2 : (x / P + 1) * P = P * (x / P) + P := by ring
  have e3 : (x / P + 1 + 1) * P = P * (x / P) + P + P := by ring
  by_cases hc : x % P + d < P
  · left
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · right
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The finite transfer with block coordinates: a block-screened residue-gap certificate for the
families in `S` and a pair-square budget for the other steps give one shift that is good for all
four steps. -/
theorem transfer (A : Finset ℕ) (Q : ℕ) (Z : ℝ) (P q : ℕ) (G S : Finset ℕ)
    (R : ℕ → ℕ → Finset ℕ)
    (hq : 0 < q) (hqQ : q ≤ Q) (hQP : Q ≤ P) (hG : G ⊆ range q) (hGne : G.Nonempty)
    (hi : ∀ s ∈ S,
      (1 + (2 * ((T3 A s).filter fun x => x % q ∉ R s (x / P)).card : ℕ) : ℝ) ≤ Z)
    (hii : ∀ d ∈ (Icc 1 Q).filter (fun d => (d - 1) % q ∈ G), ∀ s ∈ S, ∀ b, ∀ a ∈ R s b,
      (a + d) % q ∉ R s b ∧ (a + d) % q ∉ R s (b + 1))
    (hiii : (∑ s ∈ Icc 1 4 \ S, ((((T3 A s).card) ^ 2 : ℕ) : ℝ)) ≤
      2 * (((Q / q) * G.card : ℕ) : ℝ) * (Z - 1)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Q ∧ ∀ s : ℕ, 0 < s → s ≤ 4 →
      1 + ((A.filter (fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
        x + d + s ∈ A ∧ x + d + 2 * s ∈ A)).card : ℝ) ≤ Z := by
  obtain ⟨I, hI⟩ : ∃ I, I = G ×ˢ range (Q / q) := ⟨_, rfl⟩
  let dd : ℕ × ℕ → ℕ := fun p => 1 + p.1 + q * p.2
  have hdd : ∀ p, dd p = 1 + p.1 + q * p.2 := fun _ => rfl
  have hIm : ∀ i ∈ I, i.1 < q ∧ i.2 < Q / q ∧ i.1 ∈ G := by
    intro i hi'
    rw [hI, Finset.mem_product, Finset.mem_range] at hi'
    exact ⟨Finset.mem_range.mp (hG hi'.1), hi'.2, hi'.1⟩
  have hpos : ∀ i ∈ I, 0 < dd i := by
    intro i _
    rw [hdd]
    omega
  have hle : ∀ i ∈ I, dd i ≤ Q := by
    intro i hi'
    obtain ⟨h1, h2, -⟩ := hIm i hi'
    have h3 : q * (i.2 + 1) ≤ q * (Q / q) := Nat.mul_le_mul_left _ h2
    have h4 : q * (Q / q) ≤ Q := Nat.mul_div_le Q q
    have h5 : q * (i.2 + 1) = q * i.2 + q := by ring
    rw [hdd]
    omega
  have hmod : ∀ i ∈ I, (dd i - 1) % q = i.1 := by
    intro i hi'
    obtain ⟨h1, -, -⟩ := hIm i hi'
    have h2 : dd i - 1 = i.1 + q * i.2 := by
      rw [hdd]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hinj : Set.InjOn dd (I : Set (ℕ × ℕ)) := by
    intro i hi' j hj' h
    have e1 := hmod i hi'
    have e2 := hmod j hj'
    rw [h] at e1
    have e3 : i.1 = j.1 := by rw [← e1, e2]
    have e4 : q * i.2 = q * j.2 := by
      rw [hdd, hdd] at h
      omega
    exact Prod.ext e3 (Nat.eq_of_mul_eq_mul_left hq e4)
  have hIne : I.Nonempty := by
    rw [hI]
    exact Finset.Nonempty.product hGne ⟨0, Finset.mem_range.mpr (Nat.div_pos hqQ hq)⟩
  have hIcard : I.card = (Q / q) * G.card := by
    rw [hI, Finset.card_product, Finset.card_range, mul_comm]
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℕ → ℕ → ℕ,
      ∀ s d, cnt s d = ((T3 A s).filter (fun x => x + d ∈ T3 A s)).card := ⟨_, fun _ _ => rfl⟩
  have hC : ∀ s d, (A.filter (fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
        x + d + s ∈ A ∧ x + d + 2 * s ∈ A)).card ≤ cnt s d := by
    intro s d
    rw [hcnt]
    apply Finset.card_le_card
    intro x hx
    simp only [T3, Finset.mem_filter] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1, hx.2.2.1⟩, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℕ, ∀ i, F i = ∑ s ∈ Icc 1 4 \ S, cnt s (dd i) :=
    ⟨_, fun _ => rfl⟩
  have hsum : 2 * ∑ i ∈ I, F i ≤ ∑ s ∈ Icc 1 4 \ S, (T3 A s).card ^ 2 := by
    have h0 : ∑ i ∈ I, F i = ∑ s ∈ Icc 1 4 \ S, ∑ i ∈ I, cnt s (dd i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => hF i)
    rw [h0, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    have h1 := shift_pairs (T3 A s) I dd hinj hpos
    have h2 : ∑ i ∈ I, cnt s (dd i) = ∑ i ∈ I, ((T3 A s).filter (fun x => x + dd i ∈ T3 A s)).card :=
      Finset.sum_congr rfl (fun i _ => hcnt s (dd i))
    rw [h2]
    exact h1
  have hsumR : ∑ i ∈ I, (F i : ℝ) ≤ ∑ _i ∈ I, (Z - 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, hIcard]
    have h1 : ((2 * ∑ i ∈ I, F i : ℕ) : ℝ) ≤ ((∑ s ∈ Icc 1 4 \ S, (T3 A s).card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum
    push_cast at h1 hiii ⊢
    linarith
  obtain ⟨i, hiI, hFi⟩ := Finset.exists_le_of_sum_le hIne hsumR
  refine ⟨dd i, hpos i hiI, hle i hiI, ?_⟩
  intro s hs0 hs4
  have hCR : ((A.filter (fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + dd i ∈ A ∧
        x + dd i + s ∈ A ∧ x + dd i + 2 * s ∈ A)).card : ℝ) ≤ ((cnt s (dd i) : ℕ) : ℝ) := by
    exact_mod_cast hC s (dd i)
  by_cases hsS : s ∈ S
  · have hdmem : dd i ∈ (Icc 1 Q).filter (fun d => (d - 1) % q ∈ G) := by
      rw [Finset.mem_filter, Finset.mem_Icc, hmod i hiI]
      exact ⟨⟨hpos i hiI, hle i hiI⟩, (hIm i hiI).2.2⟩
    have hgap := hii (dd i) hdmem s hsS
    have h3 := hi s hsS
    have hP : 0 < P := by omega
    have hdP : dd i ≤ P := le_trans (hle i hiI) hQP
    obtain ⟨bad, hbad⟩ : ∃ bad, bad = (T3 A s).filter (fun x => x % q ∉ R s (x / P)) :=
      ⟨_, rfl⟩
    rw [← hbad] at h3
    have hcnt2 : cnt s (dd i) ≤ 2 * bad.card := by
      rw [hcnt]
      obtain ⟨C, hCdef⟩ : ∃ C, C = (T3 A s).filter (fun x => x + dd i ∈ T3 A s) := ⟨_, rfl⟩
      rw [← hCdef]
      have hsplit := Finset.card_filter_add_card_filter_not (s := C)
        (fun x => x % q ∉ R s (x / P))
      have h1 : (C.filter (fun x => x % q ∉ R s (x / P))).card ≤ bad.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hbad, Finset.mem_filter]
        rw [hCdef, Finset.mem_filter] at hx
        exact ⟨hx.1.1, hx.2⟩
      have h2 : (C.filter (fun x => ¬ x % q ∉ R s (x / P))).card ≤ bad.card := by
        apply Finset.card_le_card_of_injOn (fun x => x + dd i)
        · intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hxC : x ∈ (T3 A s).filter (fun x => x + dd i ∈ T3 A s) := hCdef ▸ hx'.1
          have hxR : x % q ∈ R s (x / P) := not_not.mp hx'.2
          have hg := hgap (x / P) (x % q) hxR
          rw [Nat.mod_add_mod] at hg
          rw [hbad]
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxC).2, ?_⟩
          rcases block_step (x := x) hP hdP with hb | hb
          · rw [hb]
            exact hg.1
          · rw [hb]
            exact hg.2
        · intro x _ y _ h
          exact Nat.add_right_cancel h
      omega
    have h4 : ((cnt s (dd i) : ℕ) : ℝ) ≤ ((2 * bad.card : ℕ) : ℝ) := by exact_mod_cast hcnt2
    linarith
  · have hsmem : s ∈ Icc 1 4 \ S := by
      rw [Finset.mem_sdiff, Finset.mem_Icc]
      exact ⟨⟨hs0, hs4⟩, hsS⟩
    have h1 : cnt s (dd i) ≤ F i := by
      rw [hF]
      exact Finset.single_le_sum (f := fun s => cnt s (dd i)) (fun _ _ => Nat.zero_le _) hsmem
    have h2 : ((cnt s (dd i) : ℕ) : ℝ) ≤ (F i : ℝ) := by exact_mod_cast h1
    linarith

end E142BlockGap

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro A Q Z T hcert
  obtain ⟨P, q, G, S, R, hq, hqQ, hQP, hG, hGne, -, hi, hii, hiii⟩ := hcert
  exact E142BlockGap.transfer A Q Z P q G S R hq hqQ hQP hG hGne hi hii hiii
