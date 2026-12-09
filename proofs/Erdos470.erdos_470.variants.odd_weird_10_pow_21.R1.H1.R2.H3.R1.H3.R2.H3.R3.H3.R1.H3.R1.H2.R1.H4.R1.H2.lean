import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main 35463769e21f280a36f72433d2ff4cbbcd2b8ab8, blob 56089778051d51c4dfd0b51d7abe0de28d4fdd5f);
-- reuses Math Neon 3's verified interval-coverage lifting and addition-only linear divisibility framework.

/-!
# Box Closure for `[(3, 1, true), (5, 2, true), (7, 1, true), (23, 2, true), (97, 1, true), (457, 1, true)]` + 2 Primes ≥ 104955 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H2`:
`closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 2, true), (97, 1, true), (457, 1, true)] 104955 2 (10 ^ 21)`.

## Proof outline
1. **Exact base and forced exponents `a = b = 1`:**
   The fixed base is `M = 3 · 5² · 7 · 23² · 97 · 457 = 12,311,271,525` with `σ(M) = 24,622,285,184`,
   `S_M = σ(M) - M = 12,311,013,659`, and deficit `D = 2M - σ(M) = 257,866`.
   Since `M · 104955² · 104957 ≥ 10^21`, both tail prime exponents are forced to `1`, so `n = M · p · q`
   with `104,955 ≤ p < q` odd primes.
2. **Exact abundance upper bounds:**
   From `2·M·p·q < σ(M)·(p+1)·(q+1)` and `p + 2 ≤ q`, monotonicity yields `p ≤ 190,969` and
   `(D·p - σ(M))·q < σ(M)·(p+1)` with `D·104,955 - σ(M) = 2,442,039,846 > 0`, giving `q ≤ 1,058,236`.
3. **Seed coverage (`L = 18, G = 1`) and multiplicative lifting:**
   The 7-divisor seed `[1, 3, 5, 7, 15, 21, 23]` (`sum = 75`) covers `[18, 57]` with gap `G = 1` and
   even missing `(2, 14)`. Extending over all `143` proper divisors of `M` yields `Covered A₀ 18 1`
   with `∑ A₀ = 12,311,013,659`. Applying `covered_union_image_mul` twice (`2·p ≤ S_M - 35` and
   `2·q ≤ S_M·(p+1) - 35`) and `covered_add_rest` (`3·M ≤ 4·S_M`) yields `Covered n.properDivisors 18 1`,
   forcing `Δ = σ(n) - 2n ≤ 17`.
4. **Unique residual excess `Δ = 14` and certified mod-6 scan:**
   Since `16 ∣ σ(M) ∣ σ(n)`, `Δ` is even, so `Δ ∈ {2, 14}`. Since `7 ∣ M ∣ n` and `7 ∣ σ(M) ∣ σ(n)`,
   `7 ∣ Δ`, immediately eliminating `Δ = 2` and forcing **`Δ = 14` uniquely**.
   Since `3 ∣ M ∣ n` and `3 ∤ 14`, `(p + 1) % 3 ≠ 0`, forcing `p ≡ 1 (mod 6)`, i.e.
   `p = 104,959 + 6·k` (`0 ≤ k < 14,336`). Two `7,168`-step `checkLinearMod` certificates confirm
   `(D·p - σ(M)) ∤ (σ(M)·(p+1) - 14)` for every `k < 14,336`, closing the box.
-/

namespace Erdos470Tail104955H2

private def BOUND : ℕ := 10 ^ 21
private def M0 : ℕ := 12311271525
private def sM0 : ℕ := 24622285184
private def SM0 : ℕ := 12311013659
private def D0 : ℕ := 257866

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_ge_pow_add_one {p : ℕ} (_hp : 0 < p) : ∀ e, 1 ≤ e → p ^ e + 1 ≤ sigmaPE p e
  | 0, h => by omega
  | 1, _ => by simp [sigmaPE]
  | e + 2, _ => by
      have h1 : 1 ≤ sigmaPE p (e + 1) := sigmaPE_pos p (e + 1)
      change p ^ (e + 2) + 1 ≤ sigmaPE p (e + 1) + p ^ (e + 2)
      omega

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private def Covered (A : Finset ℕ) (L G : ℕ) : Prop :=
  2 * L ≤ ∑ x ∈ A, x ∧
  (∀ t, L ≤ t → t ≤ (∑ x ∈ A, x) - L → ∃ B ⊆ A, ∑ x ∈ B, x = t) ∧
  (∀ t, t + G ≤ ∑ x ∈ A, x → ∃ B ⊆ A, t ≤ ∑ x ∈ B, x ∧ ∑ x ∈ B, x ≤ t + G)

private lemma covered_insert {A : Finset ℕ} {L G x : ℕ}
    (hcov : Covered A L G) (hx : x ∉ A)
    (hLG : L + G ≤ ∑ a ∈ A, a) (hle : x ≤ (∑ a ∈ A, a) - 2 * L + 1) :
    Covered (insert x A) L G := by
  set S := ∑ a ∈ A, a
  have hsum : ∑ a ∈ insert x A, a = S + x := by rw [Finset.sum_insert hx]; exact add_comm x S
  rcases hcov with ⟨h2L, hint, hgap⟩
  have hint' : ∀ t, L ≤ t → t ≤ S + x - L → ∃ B ⊆ insert x A, ∑ a ∈ B, a = t := by
    intro t ht1 ht2
    by_cases hts : t ≤ S - L
    · obtain ⟨B, hBA, hBsum⟩ := hint t ht1 hts
      exact ⟨B, Finset.Subset.trans hBA (Finset.subset_insert x A), hBsum⟩
    · obtain ⟨B, hBA, hBsum⟩ := hint (t - x) (by omega) (by omega)
      have hxB : x ∉ B := fun h => hx (hBA h)
      refine ⟨insert x B, Finset.insert_subset_insert x hBA, ?_⟩
      rw [Finset.sum_insert hxB, hBsum]; omega
  refine ⟨by rw [hsum]; omega, by rw [hsum]; exact hint', ?_⟩
  rw [hsum]; intro t htG
  by_cases ht1 : t + G ≤ S
  · obtain ⟨B, hBA, hlo, hhi⟩ := hgap t ht1
    exact ⟨B, Finset.Subset.trans hBA (Finset.subset_insert x A), hlo, hhi⟩
  · by_cases ht2 : t ≤ S + x - L
    · obtain ⟨B, hBsub, hBsum⟩ := hint' t (by omega) ht2
      exact ⟨B, hBsub, by omega, by omega⟩
    · set u := S + x - (t + G)
      obtain ⟨B, hBA, hlo, hhi⟩ := hgap u (by omega)
      have hBsub : B ⊆ insert x A := Finset.Subset.trans hBA (Finset.subset_insert x A)
      have hsdiff : ∑ a ∈ insert x A \ B, a + ∑ a ∈ B, a = S + x := by
        rw [← hsum]; exact Finset.sum_sdiff hBsub
      exact ⟨insert x A \ B, Finset.sdiff_subset, by omega, by omega⟩

private lemma covered_union_image_mul {A B : Finset ℕ} {L G p : ℕ}
    (hA : Covered A L G) (hB : Covered B L G)
    (hdisj : Disjoint A (B.image (p * ·))) (hp : 0 < p)
    (hLG : L + G ≤ ∑ a ∈ A, a) (hGp : (G + 1) * p ≤ (∑ a ∈ A, a) - 2 * L + 1) :
    Covered (A ∪ B.image (p * ·)) L G := by
  set SA := ∑ a ∈ A, a
  set SB := ∑ b ∈ B, b
  have hinj : Function.Injective (p * ·) := fun x y hxy => Nat.eq_of_mul_eq_mul_left hp hxy
  have hsum_img : ∑ y ∈ B.image (p * ·), y = p * SB := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.mul_sum]
  have hsumC : ∑ c ∈ A ∪ B.image (p * ·), c = SA + p * SB := by
    rw [Finset.sum_union hdisj, hsum_img]
  rcases hA with ⟨hA2L, hAint, hAgap⟩
  rcases hB with ⟨hB2L, _, hBgap⟩
  have hint' : ∀ t, L ≤ t → t ≤ SA + p * SB - L →
      ∃ C ⊆ A ∪ B.image (p * ·), ∑ c ∈ C, c = t := by
    intro t ht1 ht2
    by_cases hts : t ≤ SA - L
    · obtain ⟨A', hA'sub, hA'sum⟩ := hAint t ht1 hts
      exact ⟨A', Finset.Subset.trans hA'sub Finset.subset_union_left, hA'sum⟩
    · set rem := t - (SA - L)
      set lo := (rem + p - 1) / p
      have hmod : p * lo + (rem + p - 1) % p = rem + p - 1 := Nat.div_add_mod (rem + p - 1) p
      have hlt : (rem + p - 1) % p < p := Nat.mod_lt _ hp
      have hlo_ge : rem ≤ p * lo := by omega
      have hlo_le : p * lo ≤ rem + p - 1 := by omega
      have hrem_le : rem ≤ p * SB := by omega
      have hlo_SB : lo ≤ SB := by
        have hpsb : p * (SB + 1) = p * SB + p := by ring
        have h2 : lo < SB + 1 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hpick : ∃ B' ⊆ B, rem ≤ p * (∑ b ∈ B', b) ∧ p * (∑ b ∈ B', b) ≤ t - L := by
        have hrem_eq : rem + (SA - L) = t := by omega
        by_cases hloG : lo + G ≤ SB
        · obtain ⟨B', hB'sub, hblo, hbhi⟩ := hBgap lo hloG
          refine ⟨B', hB'sub, le_trans hlo_ge (Nat.mul_le_mul_left p hblo), ?_⟩
          have h1 : p * (∑ b ∈ B', b) ≤ p * (lo + G) := Nat.mul_le_mul_left p hbhi
          have h2 : p * (lo + G) = p * lo + G * p := by ring
          have h3 : (G + 1) * p = G * p + p := by ring
          omega
        · refine ⟨B, Finset.Subset.refl B, hrem_le, ?_⟩
          have h1 : p * SB ≤ p * (lo + G - 1) := Nat.mul_le_mul_left p (by omega)
          have h2 : p * (lo + G - 1) + p = p * lo + G * p := by
            calc
              p * (lo + G - 1) + p = p * ((lo + G - 1) + 1) := by ring
              _ = p * (lo + G) := by rw [Nat.sub_add_cancel (by omega)]
              _ = p * lo + G * p := by ring
          have h3 : (G + 1) * p = G * p + p := by ring
          change p * SB ≤ t - L; omega
      obtain ⟨B', hB'sub, hb1, hb2⟩ := hpick
      set b := ∑ x ∈ B', x
      obtain ⟨A', hA'sub, hA'sum⟩ := hAint (t - p * b) (by omega) (by omega)
      have hdisj' : Disjoint A' (B'.image (p * ·)) :=
        Disjoint.mono hA'sub (Finset.image_subset_image hB'sub) hdisj
      refine ⟨A' ∪ B'.image (p * ·),
        Finset.union_subset_union hA'sub (Finset.image_subset_image hB'sub), ?_⟩
      rw [Finset.sum_union hdisj', Finset.sum_image (fun x _ y _ h => hinj h),
        ← Finset.mul_sum, hA'sum]
      change (t - p * b) + p * b = t; omega
  refine ⟨by rw [hsumC]; omega, by rw [hsumC]; exact hint', ?_⟩
  rw [hsumC]; intro t htG
  by_cases ht1 : t + G ≤ SA
  · obtain ⟨A', hA'sub, hlo, hhi⟩ := hAgap t ht1
    exact ⟨A', Finset.Subset.trans hA'sub Finset.subset_union_left, hlo, hhi⟩
  · by_cases ht2 : t ≤ SA + p * SB - L
    · obtain ⟨C, hCsub, hCsum⟩ := hint' t (by omega) ht2
      exact ⟨C, hCsub, by omega, by omega⟩
    · set u := SA + p * SB - (t + G)
      obtain ⟨A', hA'sub, hlo, hhi⟩ := hAgap u (by omega)
      have hA'C : A' ⊆ A ∪ B.image (p * ·) := Finset.Subset.trans hA'sub Finset.subset_union_left
      have hsdiff : ∑ c ∈ (A ∪ B.image (p * ·)) \ A', c + ∑ c ∈ A', c = SA + p * SB := by
        rw [← hsumC]; exact Finset.sum_sdiff hA'C
      exact ⟨(A ∪ B.image (p * ·)) \ A', Finset.sdiff_subset, by omega, by omega⟩

private lemma covered_add_rest {A S : Finset ℕ} {n : ℕ}
    (hAS : A ⊆ S) (hA : Covered A 18 1)
    (hLG : 19 ≤ ∑ a ∈ A, a) (hS : ∀ r ∈ S, 3 * r ≤ n)
    (hsum : 3 * n ≤ 4 * ∑ a ∈ A, a) (hn : 12311271525 ≤ n) :
    Covered S 18 1 := by
  have haux : ∀ R : Finset ℕ, Disjoint A R → (∀ r ∈ R, 3 * r ≤ n) → Covered (A ∪ R) 18 1 := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _ _; simpa using hA
    | @insert r R hr ih =>
      intro hdisj hR
      have hdisj' : Disjoint A R := Disjoint.mono_right (Finset.subset_insert r R) hdisj
      have hcovR := ih hdisj' (fun x hx => hR x (Finset.mem_insert_of_mem hx))
      have hr_not : r ∉ A ∪ R := by
        rw [Finset.mem_union]; push Not
        exact ⟨fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self r R), hr⟩
      have hsum_le : ∑ a ∈ A, a ≤ ∑ a ∈ A ∪ R, a := Finset.sum_le_sum_of_subset Finset.subset_union_left
      have hr3 : 3 * r ≤ n := hR r (Finset.mem_insert_self r R)
      have heq : A ∪ insert r R = insert r (A ∪ R) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [heq]
      exact covered_insert hcovR hr_not (le_trans hLG hsum_le) (by omega)
  rw [← Finset.union_sdiff_of_subset hAS]
  exact haux (S \ A) disjoint_sdiff_self_right (fun r hr => hS r (Finset.sdiff_subset hr))

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | a :: rest => let m := subsetMask rest; m ||| (m <<< a)

private lemma subsetMask_sound :
    ∀ {L : List ℕ}, L.Nodup → ∀ t, (subsetMask L).testBit t = true →
      ∃ B ⊆ L.toFinset, ∑ x ∈ B, x = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k => simp [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
    exact ⟨∅, Finset.empty_subset _, by simp [ht0]⟩
  | a :: rest, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ht1 | ⟨hat, ht2⟩
    · obtain ⟨B, hBsub, hBsum⟩ := subsetMask_sound hnd.2 t ht1
      exact ⟨B, fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp (hBsub hx))), hBsum⟩
    · obtain ⟨B, hBsub, hBsum⟩ := subsetMask_sound hnd.2 (t - a) ht2
      have haB : a ∉ B := fun h => hnd.1 (List.mem_toFinset.mp (hBsub h))
      refine ⟨insert a B, ?_, by rw [Finset.sum_insert haB, hBsum]; omega⟩
      intro x hx; rw [Finset.mem_insert] at hx; rw [List.mem_toFinset]
      rcases hx with rfl | hxB
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (List.mem_toFinset.mp (hBsub hxB))

private def checkSeedG1 (seed : List ℕ) (L : ℕ) (evMiss : List ℕ) : Bool :=
  let S := seed.sum
  let m := subsetMask seed
  decide (2 * L ≤ S) &&
  decide (L + 1 ≤ S) &&
  (List.range (S - 2 * L + 1)).all (fun i => m.testBit (L + i)) &&
  (List.range S).all (fun t => m.testBit t || m.testBit (t + 1)) &&
  (List.range L).all (fun k => !(decide (1 ≤ k) && decide (k % 2 = 0)) || m.testBit k || evMiss.contains k)

private lemma sum_toFinset_of_nodup : ∀ {L : List ℕ}, L.Nodup → ∑ x ∈ L.toFinset, x = L.sum
  | [], _ => by simp
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      List.sum_cons, sum_toFinset_of_nodup hnd.2]

private def checkInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkInc (b :: rest)

private lemma pairwise_lt_of_checkInc : ∀ {L : List ℕ}, checkInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_lt_of_checkInc h.2
    have htail' := List.pairwise_cons.mp htail
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, htail⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans h.1 (htail'.1 x hx')

private lemma checkSeedG1_sound {seed evMiss : List ℕ} {L : ℕ}
    (hinc : checkInc seed = true) (hchk : checkSeedG1 seed L evMiss = true) :
    Covered seed.toFinset L 1 ∧
    ∑ x ∈ seed.toFinset, x = seed.sum ∧
    L + 1 ≤ ∑ x ∈ seed.toFinset, x ∧
    (∀ t, 1 ≤ t → t ≤ L - 1 → Even t →
      (¬ ∃ B ⊆ seed.toFinset, ∑ x ∈ B, x = t) → t ∈ evMiss) := by
  have hnd : seed.Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hsum : ∑ x ∈ seed.toFinset, x = seed.sum := sum_toFinset_of_nodup hnd
  simp only [checkSeedG1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨h2L, hL1⟩, hint_b⟩, hgap_b⟩, hev_b⟩
  refine ⟨⟨by rw [hsum]; exact h2L, ?_, ?_⟩, hsum, by rw [hsum]; exact hL1, ?_⟩
  · rw [hsum]; intro t ht1 ht2
    have hm := hint_b (t - L) (List.mem_range.mpr (by omega))
    rw [show L + (t - L) = t by omega] at hm
    exact subsetMask_sound hnd t hm
  · rw [hsum]; intro t htG
    have hm := hgap_b t (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true] at hm
    rcases hm with h0 | h1
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd t h0
      exact ⟨B, hBs, by omega, by omega⟩
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd (t + 1) h1
      exact ⟨B, hBs, by omega, by omega⟩
  · intro t ht1 ht2 hev hmiss
    have h1 := hev_b t (List.mem_range.mpr (by omega))
    have ht2mod : t % 2 = 0 := by obtain ⟨k, rfl⟩ := hev; omega
    simp only [ht1, ht2mod, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
    rcases h1 with hmask | hres
    · exact False.elim (hmiss (subsetMask_sound hnd t hmask))
    · exact hres

private def mergeListFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeListFuel k xs (y :: ys) else y :: mergeListFuel k (x :: xs) ys

private def mergeSortFuel : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let n := xs.length / 2
    let l := mergeSortFuel fuel (xs.take n)
    let r := mergeSortFuel fuel (xs.drop n)
    mergeListFuel (l.length + r.length + 1) l r

private def sortList (xs : List ℕ) : List ℕ := mergeSortFuel 12 xs

private def checkStep (L cur : ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest => decide (v + (2 * L - 1) ≤ cur) && checkStep L (cur + v) rest

private lemma covered_of_checkStep_G1 {A : Finset ℕ} {L : ℕ} (hA : Covered A L 1) (hLG : L + 1 ≤ ∑ a ∈ A, a) :
    ∀ {xs : List ℕ}, xs.Nodup → (∀ x ∈ xs, x ∉ A) →
      checkStep L (∑ a ∈ A, a) xs = true →
      Covered (A ∪ xs.toFinset) L 1 ∧ ∑ x ∈ A ∪ xs.toFinset, x = (∑ a ∈ A, a) + xs.sum
  | [], _, _, _ => by simp [hA]
  | v :: rest, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hvA : v ∉ A := hdisj v (List.mem_cons_self ..)
    have hcov1 : Covered (insert v A) L 1 := covered_insert hA hvA hLG (by have := hA.1; omega)
    have hsum1 : ∑ a ∈ insert v A, a = (∑ a ∈ A, a) + v := by rw [Finset.sum_insert hvA]; exact add_comm _ _
    have hdisj' : ∀ x ∈ rest, x ∉ insert v A := by
      intro x hx hmem; rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hxA
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem v hx) hxA
    have hrec := covered_of_checkStep_G1 hcov1 (by omega) hnd.2 hdisj' (by rw [hsum1]; exact hchk.2)
    have heq : A ∪ (v :: rest).toFinset = insert v A ∪ rest.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    rw [heq, List.sum_cons, hrec.2, hsum1]
    exact ⟨hrec.1, by omega⟩

private def divsOfList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divsOfList rest
    (List.range (e + 1)).flatMap fun k => ds.map (p ^ k * ·)

private def seed18 : List ℕ := [1, 3, 5, 7, 15, 21, 23]
private def ev18 : List ℕ := [2, 14]
private def baseSpec : List (ℕ × ℕ) := [(3, 1), (5, 2), (7, 1), (23, 2), (97, 1), (457, 1)]

private lemma seed18_ok : checkInc seed18 = true ∧ checkSeedG1 seed18 18 ev18 = true := by decide +kernel

private def checkFixedBase : Bool :=
  let big := sortList ((divsOfList baseSpec).filter fun x => !seed18.contains x && decide (x < M0))
  checkInc big &&
  seed18.all (fun a => decide (M0 % a = 0) && decide (a < M0)) &&
  big.all (fun x => !seed18.contains x && decide (x < M0) && decide (M0 % x = 0)) &&
  checkStep 18 seed18.sum big &&
  decide (seed18.sum + big.sum = SM0)

private lemma checkFixedBase_ok : checkFixedBase = true := by decide +kernel

private lemma baseA0_exists :
    ∃ A0 : Finset ℕ, seed18.toFinset ⊆ A0 ∧
      (∀ x ∈ A0, x ∣ M0 ∧ x < M0) ∧
      Covered A0 18 1 ∧ ∑ x ∈ A0, x = SM0 := by
  have hsd := checkSeedG1_sound seed18_ok.1 seed18_ok.2
  have hchk := checkFixedBase_ok
  set big := sortList ((divsOfList baseSpec).filter fun x => !seed18.contains x && decide (x < M0))
  simp only [checkFixedBase, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hinc, hseedD⟩, hbigD⟩, hstep⟩, hsumEq⟩
  have hnd : big.Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hdisj : ∀ x ∈ big, x ∉ seed18.toFinset := by
    intro x hx hm
    have h1 := (hbigD x hx).1.1
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 (List.mem_toFinset.mp hm)
  have hcov := covered_of_checkStep_G1 hsd.1 hsd.2.2.1 hnd hdisj (by rw [hsd.2.1]; exact hstep)
  refine ⟨seed18.toFinset ∪ big.toFinset, Finset.subset_union_left, ?_, hcov.1, ?_⟩
  · intro x hx; rw [Finset.mem_union] at hx
    rcases hx with hs | hb
    · have h1 := hseedD x (List.mem_toFinset.mp hs)
      exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
    · have h1 := hbigD x (List.mem_toFinset.mp hb)
      exact ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1.2⟩
  · rw [hcov.2, hsd.2.1]; exact hsumEq

-- Addition-only linear divisibility loop for Δ = 14, p = 104959 + 6*k (0 ≤ k < 14336)
private def checkLinearMod (stepD stepN : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, denom, num =>
    if num % denom = 0 then false
    else checkLinearMod stepD stepN count (denom + stepD) (num + stepN)

private lemma checkLinearMod_sound {stepD stepN : ℕ} :
    ∀ (count denom num : ℕ),
      checkLinearMod stepD stepN count denom num = true →
      ∀ k, k < count → (num + k * stepN) % (denom + k * stepD) ≠ 0
  | 0, _, _, _, _, hk => by omega
  | count + 1, denom, num, hchk, k, hk => by
      simp only [checkLinearMod] at hchk
      by_cases h0 : num % denom = 0
      · simp only [h0, ↓reduceIte] at hchk; cases hchk
      · simp only [h0, ↓reduceIte] at hchk
        cases k with
        | zero => simpa using h0
        | succ k' =>
          have hrec := checkLinearMod_sound count (denom + stepD) (num + stepN) hchk k' (by omega)
          have h1 : num + stepN + k' * stepN = num + (k' + 1) * stepN := by ring
          have h2 : denom + stepD + k' * stepD = denom + (k' + 1) * stepD := by ring
          rwa [h1, h2] at hrec

private lemma scan_e14_part1 :
    checkLinearMod (6 * D0) (6 * sM0) 7168 (D0 * 104959 - sM0) (sM0 * 104960 - 14) = true := by
  decide +kernel

private lemma scan_e14_part2 :
    checkLinearMod (6 * D0) (6 * sM0) 7168 (D0 * 147967 - sM0) (sM0 * 147968 - 14) = true := by
  decide +kernel

private lemma prime_97 : Nat.Prime 97 := by decide +kernel
private lemma prime_457 : Nat.Prime 457 := by decide +kernel

private lemma sum_divisors_M0 : ∑ m ∈ M0.divisors, m = sM0 := by
  have hM : M0 = 3 ^ 1 * (5 ^ 2 * (7 ^ 1 * (23 ^ 2 * (97 ^ 1 * 457 ^ 1)))) := by decide +kernel
  rw [hM]
  rw [Nat.Coprime.sum_divisors_mul (by decide +kernel),
      Nat.Coprime.sum_divisors_mul (by decide +kernel),
      Nat.Coprime.sum_divisors_mul (by decide +kernel),
      Nat.Coprime.sum_divisors_mul (by decide +kernel),
      Nat.Coprime.sum_divisors_mul (by decide +kernel),
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE prime_97,
      sum_divisors_prime_pow_eq_sigmaPE prime_457]
  decide +kernel

private lemma ge_104959_of_mod6 {p : ℕ} (hlo : 104955 ≤ p) (h6 : p % 6 = 1) : 104959 ≤ p := by omega

private lemma sub_add_eq_sub {a b c d : ℕ} (h1 : a = b + c) (h2 : d ≤ b) : b - d + c = a - d := by omega

private lemma close_e14_mod6 {p : ℕ}
    (hlo : 104959 ≤ p) (hhi : p ≤ 190969) (h6 : p % 6 = 1)
    (hmod0 : (sM0 * (p + 1) - 14) % (D0 * p - sM0) = 0) : False := by
  by_cases hhalf : p < 147967
  · set k := (p - 104959) / 6
    have hp_eq : 104959 + 6 * k = p := by omega
    have hk_lt : k < 7168 := by omega
    have hres := checkLinearMod_sound 7168 (D0 * 104959 - sM0) (sM0 * 104960 - 14) scan_e14_part1 k hk_lt
    have hden : D0 * 104959 - sM0 + k * (6 * D0) = D0 * p - sM0 :=
      sub_add_eq_sub (by rw [← hp_eq]; ring) (by decide +kernel)
    have hnum : sM0 * 104960 - 14 + k * (6 * sM0) = sM0 * (p + 1) - 14 :=
      sub_add_eq_sub (by rw [← hp_eq]; ring) (by decide +kernel)
    rw [hden, hnum] at hres
    exact hres hmod0
  · set k := (p - 147967) / 6
    have hp_eq : 147967 + 6 * k = p := by omega
    have hk_lt : k < 7168 := by omega
    have hres := checkLinearMod_sound 7168 (D0 * 147967 - sM0) (sM0 * 147968 - 14) scan_e14_part2 k hk_lt
    have hden : D0 * 147967 - sM0 + k * (6 * D0) = D0 * p - sM0 :=
      sub_add_eq_sub (by rw [← hp_eq]; ring) (by decide +kernel)
    have hnum : sM0 * 147968 - 14 + k * (6 * sM0) = sM0 * (p + 1) - 14 :=
      sub_add_eq_sub (by rw [← hp_eq]; ring) (by decide +kernel)
    rw [hden, hnum] at hres
    exact hres hmod0

private theorem r1_h4_r1_h2_tail104955_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, hfold, hlen2⟩ ⟨hP_all, hpw⟩
  dsimp only
  intro hnB hweird hdef
  clear hP_all hpw hdef
  -- 1. Unpack xs = [(3,1), (5,2), (7,1), (23,2), (97,1), (457,1)] and ys = [(p, a), (q, b)]
  have hlen_xs : xs.length = 6 := by simpa using hslots.length_eq.symm
  rcases xs with _ | ⟨⟨_, e3⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e5⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e7⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e23⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e97⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e457⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | _; swap; · simp at hlen_xs
  clear hlen_xs
  rcases hslots with _ | ⟨hs3, hslots⟩
  rcases hslots with _ | ⟨hs5, hslots⟩
  rcases hslots with _ | ⟨hs7, hslots⟩
  rcases hslots with _ | ⟨hs23, hslots⟩
  rcases hslots with _ | ⟨hs97, hslots⟩
  rcases hslots with _ | ⟨hs457, hnil_slots⟩
  clear hnil_slots
  dsimp only at hs3 hs5 hs7 hs23 hs97 hs457
  rcases hs3 with ⟨_, rfl, _, he3⟩; have : e3 = 1 := (he3 rfl).symm; subst this; clear he3
  rcases hs5 with ⟨_, rfl, _, he5⟩; have : e5 = 2 := (he5 rfl).symm; subst this; clear he5
  rcases hs7 with ⟨_, rfl, _, he7⟩; have : e7 = 1 := (he7 rfl).symm; subst this; clear he7
  rcases hs23 with ⟨_, rfl, _, he23⟩; have : e23 = 2 := (he23 rfl).symm; subst this; clear he23
  rcases hs97 with ⟨_, rfl, _, he97⟩; have : e97 = 1 := (he97 rfl).symm; subst this; clear he97
  rcases hs457 with ⟨_, rfl, _, he457⟩; have : e457 = 1 := (he457 rfl).symm; subst this; clear he457
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen2
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen2
  rcases ys with _ | ⟨_, _⟩
  swap; · simp at hlen2
  clear hlen2
  rcases y1 with ⟨p, a⟩; rcases y2 with ⟨q, b⟩
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp_lo, _, hpP, hpOdd, ha1, hq_ge, _, hqP, hqOdd, hb1, _⟩
  generalize hn_def : (([(3, 1), (5, 2), (7, 1), (23, 2), (97, 1), (457, 1)] ++ [(p, a), (q, b)]).map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n at hnB hweird
  have hn_eq_ab : n = M0 * (p ^ a * q ^ b) := by
    rw [← hn_def]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have hM : 3 ^ 1 * (5 ^ 2 * (7 ^ 1 * (23 ^ 2 * (97 ^ 1 * 457 ^ 1)))) = M0 := by decide +kernel
    rw [← hM]; ring
  clear hn_def
  have hM0_val : M0 = 12311271525 := rfl
  have hSM0_val : SM0 = 12311013659 := rfl
  -- 2. Force a = 1 and b = 1 from n < 10^21
  have ha_eq1 : a = 1 := by
    by_contra hne
    have h1 : 104955 ^ 2 ≤ p ^ a :=
      le_trans (Nat.pow_le_pow_left hp_lo 2) (Nat.pow_le_pow_right hpP.pos (by omega))
    have h2 : 104957 ≤ q ^ b := le_trans (by omega) (Nat.le_self_pow (by omega) q)
    have h3 : M0 * (104955 ^ 2 * 104957) ≤ n := by
      rw [hn_eq_ab]; exact Nat.mul_le_mul_left M0 (Nat.mul_le_mul h1 h2)
    have h4 : BOUND ≤ M0 * (104955 ^ 2 * 104957) := by decide +kernel
    omega
  have hb_eq1 : b = 1 := by
    by_contra hne
    have h1 : 104955 ≤ p ^ a := le_trans hp_lo (Nat.le_self_pow (by omega) p)
    have h2 : 104957 ^ 2 ≤ q ^ b :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hqP.pos (by omega))
    have h3 : M0 * (104955 * 104957 ^ 2) ≤ n := by
      rw [hn_eq_ab]; exact Nat.mul_le_mul_left M0 (Nat.mul_le_mul h1 h2)
    have h4 : BOUND ≤ M0 * (104955 * 104957 ^ 2) := by decide +kernel
    omega
  subst ha_eq1; subst hb_eq1
  have hn_eq : n = M0 * p * q := by rw [hn_eq_ab, pow_one, pow_one]; ring
  have hcop_M_p : Nat.Coprime M0 p := by
    rw [show M0 = 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 by decide +kernel]
    exact ((((((Nat.coprime_primes (by decide) hpP).mpr (by omega)).mul_left
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by decide) hpP).mpr (by omega)))).mul_left
      ((Nat.coprime_primes (by decide) hpP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by decide) hpP).mpr (by omega)))).mul_left
      ((Nat.coprime_primes prime_97 hpP).mpr (by omega))).mul_left
      ((Nat.coprime_primes prime_457 hpP).mpr (by omega))
  have hcop_M_q : Nat.Coprime M0 q := by
    rw [show M0 = 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 by decide +kernel]
    exact ((((((Nat.coprime_primes (by decide) hqP).mpr (by omega)).mul_left
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by decide) hqP).mpr (by omega)))).mul_left
      ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by decide) hqP).mpr (by omega)))).mul_left
      ((Nat.coprime_primes prime_97 hqP).mpr (by omega))).mul_left
      ((Nat.coprime_primes prime_457 hqP).mpr (by omega))
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr (by omega)
  have hcop_Mp_q : Nat.Coprime (M0 * p) q := hcop_M_q.mul_left hcop_pq
  have hsig_n : ∑ m ∈ n.divisors, m = sM0 * (p + 1) * (q + 1) := by
    rw [hn_eq, Nat.Coprime.sum_divisors_mul hcop_Mp_q, Nat.Coprime.sum_divisors_mul hcop_M_p, sum_divisors_M0]
    have hsp : ∑ m ∈ p.divisors, m = p + 1 := by
      have := sum_divisors_prime_pow_eq_sigmaPE hpP 1
      rw [pow_one] at this; rw [this]; simp [sigmaPE]; ring
    have hsq : ∑ m ∈ q.divisors, m = q + 1 := by
      have := sum_divisors_prime_pow_eq_sigmaPE hqP 1
      rw [pow_one] at this; rw [this]; simp [sigmaPE]; ring
    rw [hsp, hsq]
  have hn_odd : Odd n := by
    rw [hn_eq]; exact ((show Odd M0 from ⟨6155635762, by decide +kernel⟩).mul hpOdd).mul hqOdd
  have hn_pos : 0 < n := hn_odd.pos
  have hdiv_split : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    exact add_comm _ _
  have hab_n : 2 * n < ∑ m ∈ n.divisors, m := by
    have hAb : n < ∑ m ∈ n.properDivisors, m := hweird.1; omega
  have hnot_pp : ¬ ∃ B ⊆ n.properDivisors, ∑ m ∈ B, m = n :=
    fun ⟨B, hBs, hBe⟩ => hweird.2 ⟨hn_pos, B, hBs, hBe⟩
  -- 3. Exact abundance upper bounds: p ≤ 190969 and q ≤ 1058236
  have hab_pq : 2 * M0 * p * q < sM0 * (p + 1) * (q + 1) := by
    rw [hsig_n, hn_eq] at hab_n; linarith
  have hp_hi : p ≤ 190969 := by
    by_contra hgt
    have hp_ge : 190970 ≤ p := by omega
    have hq_rat : (q + 1) * (p + 2) ≤ q * (p + 3) := by nlinarith
    have h1 : 2 * M0 * p * (p + 2) * q < sM0 * (p + 1) * (p + 3) * q := by
      calc 2 * M0 * p * (p + 2) * q = (2 * M0 * p * q) * (p + 2) := by ring
        _ < (sM0 * (p + 1) * (q + 1)) * (p + 2) := Nat.mul_lt_mul_of_pos_right hab_pq (by omega)
        _ = sM0 * (p + 1) * ((q + 1) * (p + 2)) := by ring
        _ ≤ sM0 * (p + 1) * (q * (p + 3)) := Nat.mul_le_mul_left _ hq_rat
        _ = sM0 * (p + 1) * (p + 3) * q := by ring
    have h2 : 2 * M0 * p * (p + 2) < sM0 * (p + 1) * (p + 3) := Nat.lt_of_mul_lt_mul_right h1
    have hr1 : (p + 1) * 190970 ≤ 190971 * p := by nlinarith
    have hr2 : (p + 3) * 190972 ≤ 190973 * (p + 2) := by nlinarith
    have hnum : sM0 * 190971 * 190973 ≤ 2 * M0 * 190970 * 190972 := by decide +kernel
    have h3 : (190970 * 190972) * (sM0 * (p + 1) * (p + 3)) ≤ (190970 * 190972) * (2 * M0 * p * (p + 2)) := by
      calc (190970 * 190972) * (sM0 * (p + 1) * (p + 3))
          = sM0 * ((p + 1) * 190970) * ((p + 3) * 190972) := by ring
        _ ≤ sM0 * (190971 * p) * (190973 * (p + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left sM0 hr1) hr2
        _ = (sM0 * 190971 * 190973) * (p * (p + 2)) := by ring
        _ ≤ (2 * M0 * 190970 * 190972) * (p * (p + 2)) := Nat.mul_le_mul_right _ hnum
        _ = (190970 * 190972) * (2 * M0 * p * (p + 2)) := by ring
    have h4 : sM0 * (p + 1) * (p + 3) ≤ 2 * M0 * p * (p + 2) := Nat.le_of_mul_le_mul_left h3 (by decide +kernel)
    omega
  have hDp_gt : sM0 < D0 * p := by
    have h0 : sM0 < D0 * 104955 := by decide +kernel
    exact lt_of_lt_of_le h0 (Nat.mul_le_mul_left D0 hp_lo)
  have hq_hi : q ≤ 1058236 := by
    have hD_rel : D0 + sM0 = 2 * M0 := by decide +kernel
    have hlin_lt : (D0 * p - sM0) * q < sM0 * (p + 1) := by
      have h1 : (D0 * p - sM0) * q + sM0 * q = D0 * p * q := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hDp_gt)]
      have h2 : D0 * p * q + sM0 * p * q = 2 * M0 * p * q := by
        calc D0 * p * q + sM0 * p * q = (D0 + sM0) * (p * q) := by ring
          _ = 2 * M0 * (p * q) := by rw [hD_rel]
          _ = 2 * M0 * p * q := by ring
      have h3 : sM0 * (p + 1) * (q + 1) = sM0 * p * q + sM0 * q + sM0 * (p + 1) := by ring
      omega
    have hdec : (p + 1) * (D0 * 104955 - sM0) ≤ 104956 * (D0 * p - sM0) := by
      have hge1 : sM0 ≤ D0 * 104955 := by decide +kernel
      have hge2 : sM0 ≤ D0 * p := Nat.le_of_lt hDp_gt
      zify [hge1, hge2]
      have hpz : (104955 : ℤ) ≤ p := by exact_mod_cast hp_lo
      have hDs : (0 : ℤ) ≤ (D0 : ℤ) + sM0 := by omega
      nlinarith only [hpz, hDs]
    have hq_mul : (D0 * 104955 - sM0) * q * (p + 1) < (sM0 * 104956) * (p + 1) := by
      calc (D0 * 104955 - sM0) * q * (p + 1)
          = q * ((p + 1) * (D0 * 104955 - sM0)) := by ring
        _ ≤ q * (104956 * (D0 * p - sM0)) := Nat.mul_le_mul_left q hdec
        _ = 104956 * ((D0 * p - sM0) * q) := by ring
        _ < 104956 * (sM0 * (p + 1)) := Nat.mul_lt_mul_of_pos_left hlin_lt (by decide +kernel)
        _ = (sM0 * 104956) * (p + 1) := by ring
    have hq_lt : (D0 * 104955 - sM0) * q < sM0 * 104956 := Nat.lt_of_mul_lt_mul_right hq_mul
    have hnum : sM0 * 104956 ≤ (D0 * 104955 - sM0) * 1058237 := by decide +kernel
    by_contra hgt
    have hq_ge' : 1058237 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
    exact absurd (lt_of_le_of_lt (le_trans hnum (Nat.mul_le_mul_left _ hq_ge')) hq_lt) (Nat.lt_irrefl _)
  -- 4. Base coverage + two-step multiplicative lifting -> Covered n.properDivisors 18 1
  obtain ⟨A0, hseedSub, hA0dvd, hA0cov, hA0sum⟩ := baseA0_exists
  have hdisj1 : Disjoint A0 (A0.image (p * ·)) := by
    rw [Finset.disjoint_left]; intro x hx0 hxImg
    rcases Finset.mem_image.mp hxImg with ⟨y, _, rfl⟩
    have h1 : p ∣ Nat.gcd M0 p := Nat.dvd_gcd (dvd_trans ⟨y, rfl⟩ (hA0dvd (p * y) hx0).1) (dvd_refl p)
    rw [hcop_M_p.gcd_eq_one] at h1; exact hpP.ne_one (Nat.dvd_one.mp h1)
  have hcov1 : Covered (A0 ∪ A0.image (p * ·)) 18 1 :=
    covered_union_image_mul hA0cov hA0cov hdisj1 hpP.pos (by rw [hA0sum]; decide +kernel) (by rw [hA0sum]; unfold SM0; omega)
  set A1 := A0 ∪ A0.image (p * ·)
  have hinj_p : Function.Injective (p * ·) := fun x y hxy => Nat.eq_of_mul_eq_mul_left hpP.pos hxy
  have hA1sum : ∑ x ∈ A1, x = SM0 * (p + 1) := by
    rw [Finset.sum_union hdisj1, Finset.sum_image (fun x _ y _ h => hinj_p h), ← Finset.mul_sum, hA0sum]; ring
  have hA1dvd : ∀ x ∈ A1, x ∣ M0 * p ∧ x < M0 * p := by
    intro x hx; rw [Finset.mem_union] at hx
    rcases hx with hx0 | hxImg
    · exact ⟨dvd_trans (hA0dvd x hx0).1 (dvd_mul_right M0 p),
             lt_of_lt_of_le (hA0dvd x hx0).2 (Nat.le_mul_of_pos_right M0 hpP.pos)⟩
    · rcases Finset.mem_image.mp hxImg with ⟨y, hy0, rfl⟩
      rw [mul_comm M0 p]
      exact ⟨Nat.mul_dvd_mul_left p (hA0dvd y hy0).1, Nat.mul_lt_mul_of_pos_left (hA0dvd y hy0).2 hpP.pos⟩
  have hdisj2 : Disjoint A1 (A1.image (q * ·)) := by
    rw [Finset.disjoint_left]; intro x hx1 hxImg
    rcases Finset.mem_image.mp hxImg with ⟨y, _, rfl⟩
    have h1 : q ∣ Nat.gcd (M0 * p) q := Nat.dvd_gcd (dvd_trans ⟨y, rfl⟩ (hA1dvd (q * y) hx1).1) (dvd_refl q)
    rw [hcop_Mp_q.gcd_eq_one] at h1; exact hqP.ne_one (Nat.dvd_one.mp h1)
  have hA1sum_ge : SM0 * 104956 ≤ ∑ x ∈ A1, x := by
    rw [hA1sum]; exact Nat.mul_le_mul_left SM0 (by omega)
  have hcov2 : Covered (A1 ∪ A1.image (q * ·)) 18 1 :=
    covered_union_image_mul hcov1 hcov1 hdisj2 hqP.pos
      (le_trans (by decide +kernel : 18 + 1 ≤ SM0 * 104956) hA1sum_ge)
      (le_trans (le_trans (Nat.mul_le_mul_left 2 hq_hi) (by decide +kernel : 2 * 1058236 ≤ SM0 * 104956 - 2 * 18))
        (le_trans (Nat.sub_le_sub_right hA1sum_ge (2 * 18)) (Nat.le_succ _)))
  set A2 := A1 ∪ A1.image (q * ·)
  have hinj_q : Function.Injective (q * ·) := fun x y hxy => Nat.eq_of_mul_eq_mul_left hqP.pos hxy
  have hA2sum : ∑ x ∈ A2, x = SM0 * (p + 1) * (q + 1) := by
    rw [Finset.sum_union hdisj2, Finset.sum_image (fun x _ y _ h => hinj_q h), ← Finset.mul_sum, hA1sum]; ring
  have hA2sub : A2 ⊆ n.properDivisors := by
    intro x hx; rw [Nat.mem_properDivisors, hn_eq]; rw [Finset.mem_union] at hx
    rcases hx with hx1 | hxImg
    · exact ⟨dvd_trans (hA1dvd x hx1).1 (dvd_mul_right (M0 * p) q),
             lt_of_lt_of_le (hA1dvd x hx1).2 (Nat.le_mul_of_pos_right (M0 * p) hqP.pos)⟩
    · rcases Finset.mem_image.mp hxImg with ⟨y, hy1, rfl⟩
      rw [mul_comm (M0 * p) q]
      exact ⟨Nat.mul_dvd_mul_left q (hA1dvd y hy1).1, Nat.mul_lt_mul_of_pos_left (hA1dvd y hy1).2 hqP.pos⟩
  have h3r : ∀ r ∈ n.properDivisors, 3 * r ≤ n := by
    intro r hr; rw [Nat.mem_properDivisors] at hr; rcases hr.1 with ⟨k, hk⟩
    have hk3 : 3 ≤ k := by
      by_contra hlt; have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp at hk; omega
      · rw [mul_one] at hk; exact Nat.lt_irrefl r (hk ▸ hr.2)
      · obtain ⟨m, hm⟩ := hn_odd; omega
    calc 3 * r = r * 3 := by ring
      _ ≤ r * k := Nat.mul_le_mul_left r hk3
      _ = n := hk.symm
  have hrat_n : 3 * n ≤ 4 * ∑ x ∈ A2, x := by
    rw [hn_eq, hA2sum]
    have hM_rat : 3 * M0 ≤ 4 * SM0 := by decide +kernel
    calc 3 * (M0 * p * q) = (3 * M0) * (p * q) := by ring
      _ ≤ (4 * SM0) * ((p + 1) * (q + 1)) := Nat.mul_le_mul hM_rat (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * (SM0 * (p + 1) * (q + 1)) := by ring
  have hcov_n : Covered n.properDivisors 18 1 :=
    covered_add_rest hA2sub hcov2
      (by rw [hA2sum, mul_assoc]; exact le_trans (by decide +kernel : 19 ≤ SM0)
            (Nat.le_mul_of_pos_right SM0 (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos q))))
      h3r hrat_n (by rw [hn_eq, mul_assoc]; exact Nat.le_mul_of_pos_right M0 (Nat.mul_pos hpP.pos hqP.pos))
  -- 5. Force Δ = 14 uniquely!
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hΔ_le17 : Δ ≤ 17 := by
    by_contra hgt
    have hn_ge18 : 18 ≤ n := le_trans (by decide +kernel : 18 ≤ M0)
      (by rw [hn_eq, mul_assoc]; exact Nat.le_mul_of_pos_right M0 (Nat.mul_pos hpP.pos hqP.pos))
    have hn_le_sub : n ≤ (∑ m ∈ n.properDivisors, m) - 18 := by
      have hΔ18 : 18 ≤ Δ := Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
      have h1 : 2 * n + 18 ≤ ∑ m ∈ n.divisors, m := by
        have := Nat.add_le_add_left hΔ18 (2 * n)
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hab_n)] at this
      have h2 : n + 18 ≤ ∑ m ∈ n.properDivisors, m := by linarith [hdiv_split, h1]
      exact Nat.le_sub_of_add_le h2
    exact hnot_pp (hcov_n.2.1 n hn_ge18 hn_le_sub)
  have hseed_sub_n : seed18.toFinset ⊆ n.properDivisors := by
    intro x hx; have h1 := hA0dvd x (hseedSub hx)
    have hM_dvd : M0 ∣ n := ⟨p * q, by rw [hn_eq]; ring⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hM_dvd, lt_of_lt_of_le h1.2 (Nat.le_of_dvd hn_pos hM_dvd)⟩
  have hΔ_not_seed : ¬ ∃ B ⊆ seed18.toFinset, ∑ x ∈ B, x = Δ := by
    intro ⟨B, hBs, hBe⟩
    have hBn := Finset.Subset.trans hBs hseed_sub_n
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBn
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by
      have h1 : 2 * n + Δ = ∑ m ∈ n.divisors, m := Nat.add_sub_of_le (Nat.le_of_lt hab_n)
      linarith [hdiv_split, hsdiff, hBe, h1]⟩
  have h16_sig : 16 ∣ ∑ m ∈ n.divisors, m := by
    rw [hsig_n]; exact dvd_trans (by decide +kernel : 16 ∣ sM0) ⟨(p + 1) * (q + 1), by ring⟩
  have hΔ_even : Even Δ := by
    obtain ⟨k, hk⟩ := dvd_trans (by decide : 2 ∣ 16) h16_sig
    refine ⟨k - n, ?_⟩
    have hkn : n ≤ k := by linarith [hab_n, hk]
    have h1 : (k - n) + (k - n) = 2 * k - 2 * n := by
      have h2kn : 2 * n ≤ 2 * k := by linarith
      zify [hkn, h2kn]; linarith
    have h2 : 2 * k = ∑ m ∈ n.divisors, m := by linarith [hk]
    exact (h2 ▸ h1).symm
  have hsd := checkSeedG1_sound seed18_ok.1 seed18_ok.2
  have hΔ_mem : Δ ∈ ev18 := hsd.2.2.2 Δ (Nat.sub_pos_of_lt hab_n) hΔ_le17 hΔ_even hΔ_not_seed
  have h7_dvd_Δ : 7 ∣ Δ := by
    have h7s : 7 ∣ ∑ m ∈ n.divisors, m := by
      rw [hsig_n]; exact dvd_trans (by decide +kernel : 7 ∣ sM0) ⟨(p + 1) * (q + 1), by ring⟩
    have h7n : 7 ∣ 2 * n := by
      rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_trans (by decide +kernel : 7 ∣ M0) ⟨p * q, by ring⟩) 2
    exact Nat.dvd_sub h7s h7n
  have hΔ_eq14 : Δ = 14 := by
    simp only [ev18, List.mem_cons, List.not_mem_nil, or_false] at hΔ_mem
    rcases hΔ_mem with h2 | h14
    · rw [h2] at h7_dvd_Δ; exact False.elim ((by decide : ¬ (7 ∣ 2)) h7_dvd_Δ)
    · exact h14
  -- 6. Force p ≡ 1 (mod 6) and close by the two 7168-step checkLinearMod certificates!
  have hp_3ne : (p + 1) % 3 ≠ 0 := by
    intro h0
    have h3s : 3 ∣ ∑ m ∈ n.divisors, m := by
      rw [hsig_n]; exact dvd_trans (Nat.dvd_of_mod_eq_zero h0) ⟨sM0 * (q + 1), by ring⟩
    have h3n : 3 ∣ 2 * n := by
      rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_trans (by decide +kernel : 3 ∣ M0) ⟨p * q, by ring⟩) 2
    have h3_14 : 3 ∣ 14 := by rw [← hΔ_eq14]; exact Nat.dvd_sub h3s h3n
    exact (by decide : ¬ (3 ∣ 14)) h3_14
  have hp_mod3_ne0 : p % 3 ≠ 0 := fun h0 => by
    rcases hpP.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp_3_1 : p % 3 = 1 := by omega
  have hp_2_1 : p % 2 = 1 := by rcases hpOdd with ⟨m, hm⟩; omega
  have hp_mod6 : p % 6 = 1 := by omega
  have hp_ge_104959 : 104959 ≤ p := ge_104959_of_mod6 hp_lo hp_mod6
  have hmod0 : (sM0 * (p + 1) - 14) % (D0 * p - sM0) = 0 := by
    have hD_rel : D0 + sM0 = 2 * M0 := by decide +kernel
    have hmain : sM0 * (p + 1) * (q + 1) = 2 * M0 * p * q + 14 := by
      have h1 : 2 * n + Δ = ∑ m ∈ n.divisors, m := Nat.add_sub_of_le (Nat.le_of_lt hab_n)
      rw [hΔ_eq14, hsig_n, hn_eq] at h1; linarith
    have hlin : (D0 * p - sM0) * q = sM0 * (p + 1) - 14 := by
      have h1 : (D0 * p - sM0) * q + sM0 * q = D0 * p * q := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hDp_gt)]
      have h2 : D0 * p * q + sM0 * p * q = 2 * M0 * p * q := by
        calc D0 * p * q + sM0 * p * q = (D0 + sM0) * (p * q) := by ring
          _ = 2 * M0 * (p * q) := by rw [hD_rel]
          _ = 2 * M0 * p * q := by ring
      have h3 : sM0 * (p + 1) * (q + 1) = sM0 * p * q + sM0 * q + sM0 * (p + 1) := by ring
      have h4 : (D0 * p - sM0) * q + 14 = sM0 * (p + 1) := by linarith
      exact Nat.eq_sub_of_add_eq h4
    rw [← hlin, Nat.mul_mod_right]
  exact close_e14_mod6 hp_ge_104959 hp_hi hp_mod6 hmod0

end Erdos470Tail104955H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H2 :=
  Erdos470Tail104955H2.r1_h4_r1_h2_tail104955_main
