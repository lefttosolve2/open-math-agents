import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R2
-- Credit: @joffewilliam
-- Averaging over the subsets of size twice r shows that the number of three-term progressions is at
-- least |A| cubed over 8 r squared. The hypothesis bounds that number by 8 L N.

open Erdos142 Finset

namespace OMA.ScoutThreeTerm

lemma free3 (X : Finset ℕ)
    (h : ∀ x d, 0 < d → x ∈ X → x + d ∈ X → x + 2 * d ∈ X → False) :
    (X : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  intro t ht hAP
  obtain ⟨a, d, hc, he⟩ := hAP
  exfalso
  by_cases hd : d = 0
  · have hsub : t ⊆ {a} := by
      intro y hy
      rw [he] at hy
      obtain ⟨n, _, rfl⟩ := hy
      simp [hd]
    have h1 : t.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
    have h2 : t.encard = ((3 : ℕ) : ℕ∞) := hc
    rw [h2] at h1
    have h3 : (3 : ℕ) ≤ 1 := by exact_mod_cast h1
    omega
  · have hm : ∀ n : ℕ, n < 3 → a + n • d ∈ X := by
      intro n hn
      have : a + n • d ∈ t := by
        rw [he]
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      exact ht this
    refine h a d (Nat.pos_of_ne_zero hd) ?_ ?_ ?_
    · simpa using hm 0 (by omega)
    · simpa using hm 1 (by omega)
    · simpa using hm 2 (by omega)

lemma le_r {N : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 N)
    (h : ∀ x d, 0 < d → x ∈ X → x + d ∈ X → x + 2 * d ∈ X → False) : X.card ≤ r 3 N := by
  show X.card ≤ Set.IsAPOfLengthFree.maxCard 3 N
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ⟨N, ?_⟩ ⟨X, hX, free3 X h, rfl⟩
  rintro n ⟨S, hS, _, rfl⟩
  exact (Finset.card_le_card hS).trans (by simp)

lemma r_le (N : ℕ) : r 3 N ≤ N := by
  show Set.IsAPOfLengthFree.maxCard 3 N ≤ N
  unfold Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, free3 ∅ (by simp), Finset.card_empty⟩ ?_
  rintro n ⟨S, hS, _, rfl⟩
  exact (Finset.card_le_card hS).trans (by simp)

end OMA.ScoutThreeTerm

open OMA.ScoutThreeTerm in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2.H1 := by
  intro N L A T hT hN hA hfib
  set Q := (A ×ˢ Finset.range (N + 1)).filter
    (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A) with hQdef
  -- The hypothesis bounds the number of progressions.
  have hQ : Q.card ≤ 8 * L * N := by
    set D : ℕ → Finset ℕ := fun h => (Finset.range (N + 1)).filter
      (fun d => 0 < d ∧ 3 * d ≤ h ∧ h - 3 * d ∈ A ∧ h - 2 * d ∈ A ∧ h - d ∈ A) with hDdef
    have h1 : Q.card ≤ ∑ h ∈ Finset.range (2 * N + 1), (D h).card := by
      have hsub : Q ⊆ (Finset.range (2 * N + 1)).biUnion
          (fun h => (D h).image (fun d => (h - 3 * d, d))) := by
        intro p hp
        obtain ⟨hp1, hpos, hm, hl⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpA, hpd⟩ := Finset.mem_product.1 hp1
        have b1 := Finset.mem_Icc.1 (hA hpA)
        have b2 := Finset.mem_Icc.1 (hA hl)
        have e1 : p.1 + 3 * p.2 - 3 * p.2 = p.1 := by omega
        have e2 : p.1 + 3 * p.2 - 2 * p.2 = p.1 + p.2 := by omega
        have e3 : p.1 + 3 * p.2 - p.2 = p.1 + 2 * p.2 := by omega
        refine Finset.mem_biUnion.2 ⟨p.1 + 3 * p.2, Finset.mem_range.2 (by omega),
          Finset.mem_image.2 ⟨p.2, Finset.mem_filter.2 ⟨hpd, hpos, by omega, ?_, ?_, ?_⟩, ?_⟩⟩
        · rw [e1]
          exact hpA
        · rw [e2]
          exact hm
        · rw [e3]
          exact hl
        · show (p.1 + 3 * p.2 - 3 * p.2, p.2) = p
          rw [e1]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
    have h2 : ∀ h ∈ Finset.range (2 * N + 1), (D h).card ≤ 2 * L + (if h ∈ T then N else 0) := by
      intro h hh
      by_cases hmem : h ∈ T
      · rw [if_pos hmem]
        have hsub : D h ⊆ Finset.Icc 1 N := by
          intro d hd
          obtain ⟨hr, hpos, _⟩ := Finset.mem_filter.1 hd
          have := Finset.mem_range.1 hr
          exact Finset.mem_Icc.2 ⟨hpos, by omega⟩
        have h3 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h3
        omega
      · rw [if_neg hmem]
        have hlt := Finset.mem_range.1 hh
        have a0 : ((D h).filter (fun d => d.factorization 3 % 2 = 0)).card ≤ L :=
          hfib h hlt hmem 0 (by omega)
        have a1 : ((D h).filter (fun d => d.factorization 3 % 2 = 1)).card ≤ L :=
          hfib h hlt hmem 1 (by omega)
        have e : (D h).filter (fun d => ¬ d.factorization 3 % 2 = 0)
            = (D h).filter (fun d => d.factorization 3 % 2 = 1) :=
          Finset.filter_congr fun d _ => by omega
        have s := Finset.card_filter_add_card_filter_not (s := D h)
          (fun d => d.factorization 3 % 2 = 0)
        rw [e] at s
        omega
    have h3 : ∑ h ∈ Finset.range (2 * N + 1), (if h ∈ T then N else 0) ≤ L * N := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card fun x hx => ?_) hT)
      exact (Finset.mem_filter.1 hx).2
    have h4 := h1.trans (Finset.sum_le_sum h2)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h4
    have h5 : L ≤ L * N := Nat.le_mul_of_pos_right L hN
    have e : (2 * N + 1) * (2 * L) = 4 * (L * N) + 2 * L := by ring
    have e' : 8 * L * N = 8 * (L * N) := by ring
    omega
  have hrN : r 3 N ≤ N := r_le N
  by_cases hsmall : A.card ≤ 2 * r 3 N
  · have h8 : 8 ≤ 64 * (1 + 8 * L) := by omega
    calc A.card ^ 3 ≤ (2 * r 3 N) ^ 3 := Nat.pow_le_pow_left hsmall 3
      _ = 8 * (r 3 N ^ 2 * r 3 N) := by ring
      _ ≤ 8 * (r 3 N ^ 2 * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrN)
      _ ≤ (64 * (1 + 8 * L)) * (r 3 N ^ 2 * N) := Nat.mul_le_mul_right _ h8
      _ = 64 * (1 + 8 * L) * N * r 3 N ^ 2 := by ring
  have hbig : 2 * r 3 N < A.card := not_le.1 hsmall
  have hr1 : 1 ≤ r 3 N := by
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have h := le_r (N := N) (X := {x}) (by simpa using hA hx) (by
      intro y d hd h1 h2 _
      simp only [Finset.mem_singleton] at h1 h2
      omega)
    simpa using h
  have hr2 : 2 ≤ r 3 N := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
    have hsub : ({x, y} : Finset ℕ) ⊆ Finset.Icc 1 N := by
      intro z hz
      rcases Finset.mem_insert.1 hz with h | h
      · rw [h]
        exact hA hx
      · rw [Finset.mem_singleton.1 h]
        exact hA hy
    have h := le_r hsub (by
      intro z d hd h1 h2 h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      omega)
    rwa [Finset.card_pair hxy] at h
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 3 := ⟨A.card - 3, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, 2 * r 3 N = j + 3 := ⟨2 * r 3 N - 3, by omega⟩
  have hjm : j ≤ m := by omega
  -- Every subset of size k = j + 3 has at least k - r progressions.
  have hsubset : ∀ X ∈ A.powersetCard (j + 3), j + 3 ≤ r 3 N
      + (Q.filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card := by
    intro X hX
    obtain ⟨hXA, hXc⟩ := Finset.mem_powersetCard.1 hX
    set F := Q.filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X) with hF
    have hfree : (X \ F.image Prod.fst).card ≤ r 3 N := by
      refine le_r (fun z hz => hA (hXA (Finset.mem_sdiff.1 hz).1)) ?_
      intro x d hd h1 h2 h3
      obtain ⟨x1, x2⟩ := Finset.mem_sdiff.1 h1
      have y1 := (Finset.mem_sdiff.1 h2).1
      have z1 := (Finset.mem_sdiff.1 h3).1
      apply x2
      have hbound := Finset.mem_Icc.1 (hA (hXA z1))
      refine Finset.mem_image.2 ⟨(x, d), Finset.mem_filter.2 ⟨?_, x1, y1, z1⟩, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hXA x1, Finset.mem_range.2 (by omega)⟩,
        hd, hXA y1, hXA z1⟩
    have h1 : X.card ≤ (X \ F.image Prod.fst).card + (F.image Prod.fst).card :=
      Finset.card_le_card_sdiff_add_card
    have h2 : (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
    omega
  have hcontain : ∀ p ∈ Q, ((A.powersetCard (j + 3)).filter
      (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card ≤ m.choose j := by
    intro p hp
    obtain ⟨hp1, hpos, hmid, hlast⟩ := Finset.mem_filter.1 hp
    have hfirst := (Finset.mem_product.1 hp1).1
    set S : Finset ℕ := {p.1, p.1 + p.2, p.1 + 2 * p.2} with hS
    have hS3 : S.card = 3 :=
      Finset.card_eq_three.2 ⟨p.1, p.1 + p.2, p.1 + 2 * p.2, by omega, by omega, by omega, hS⟩
    have hSA : S ⊆ A := by
      intro z hz
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]
        exact hfirst
      · rw [h]
        exact hmid
      · rw [h]
        exact hlast
    have hSX : ∀ X ∈ (A.powersetCard (j + 3)).filter
        (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X), S ⊆ X := by
      intro X hX z hz
      obtain ⟨_, a, b, c⟩ := Finset.mem_filter.1 hX
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]
        exact a
      · rw [h]
        exact b
      · rw [h]
        exact c
    have hcard : (A \ S).card = m := by
      rw [Finset.card_sdiff_of_subset hSA, hS3, hm]
      omega
    have hinj : ((A.powersetCard (j + 3)).filter
        (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card
        ≤ ((A \ S).powersetCard j).card := by
      refine Finset.card_le_card_of_injOn (fun X => X \ S) (fun X hX => ?_) ?_
      · have hX' := Finset.mem_filter.1 hX
        obtain ⟨hXA, hXc⟩ := Finset.mem_powersetCard.1 hX'.1
        refine Finset.mem_powersetCard.2
          ⟨Finset.sdiff_subset_sdiff hXA (Finset.Subset.refl _), ?_⟩
        rw [Finset.card_sdiff_of_subset (hSX X hX), hS3, hXc]
        omega
      · intro X hX Y hY h
        have e1 := Finset.sdiff_union_of_subset (hSX X hX)
        have e2 := Finset.sdiff_union_of_subset (hSX Y hY)
        have h' : X \ S = Y \ S := h
        rw [← e1, ← e2, h']
    rwa [Finset.card_powersetCard, hcard] at hinj
  have hmain : (m + 3).choose (j + 3) * (j + 3)
      ≤ (m + 3).choose (j + 3) * r 3 N + Q.card * m.choose j := by
    have h1 : ∑ _X ∈ A.powersetCard (j + 3), (j + 3)
        ≤ ∑ X ∈ A.powersetCard (j + 3), (r 3 N
          + (Q.filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card) :=
      Finset.sum_le_sum hsubset
    have h2 : ∑ X ∈ A.powersetCard (j + 3),
          (Q.filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card
        = ∑ p ∈ Q, ((A.powersetCard (j + 3)).filter
          (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h3 := Finset.sum_le_sum hcontain
    rw [Finset.sum_const, smul_eq_mul] at h3
    rw [Finset.sum_const (s := A.powersetCard (j + 3)) (b := j + 3), Finset.sum_add_distrib, h2,
      Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_powersetCard, hm] at h1
    omega
  have hred : (m + 3).choose (j + 3) * r 3 N ≤ Q.card * m.choose j := by
    have e : (m + 3).choose (j + 3) * (j + 3)
        = (m + 3).choose (j + 3) * r 3 N + (m + 3).choose (j + 3) * r 3 N := by
      rw [← hj]
      ring
    omega
  have hid : (m + 3) * (m + 2) * (m + 1) * m.choose j
      = (m + 3).choose (j + 3) * ((j + 3) * (j + 2) * (j + 1)) := by
    have a : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq m j
    have b : (m + 2) * (m + 1).choose (j + 1) = (m + 2).choose (j + 2) * (j + 2) :=
      Nat.add_one_mul_choose_eq (m + 1) (j + 1)
    have c : (m + 3) * (m + 2).choose (j + 2) = (m + 3).choose (j + 3) * (j + 3) :=
      Nat.add_one_mul_choose_eq (m + 2) (j + 2)
    calc (m + 3) * (m + 2) * (m + 1) * m.choose j
        = (m + 3) * (m + 2) * ((m + 1) * m.choose j) := by ring
      _ = (m + 3) * ((m + 2) * (m + 1).choose (j + 1)) * (j + 1) := by
          rw [a]
          ring
      _ = ((m + 3) * (m + 2).choose (j + 2)) * (j + 2) * (j + 1) := by
          rw [b]
          ring
      _ = (m + 3).choose (j + 3) * ((j + 3) * (j + 2) * (j + 1)) := by
          rw [c]
          ring
  have hCpos : 0 < (m + 3).choose (j + 3) := Nat.choose_pos (by omega)
  have hfall : r 3 N * ((m + 3) * (m + 2) * (m + 1))
      ≤ Q.card * ((j + 3) * (j + 2) * (j + 1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ hCpos
    calc (m + 3).choose (j + 3) * (r 3 N * ((m + 3) * (m + 2) * (m + 1)))
        = ((m + 3).choose (j + 3) * r 3 N) * ((m + 3) * (m + 2) * (m + 1)) := by ring
      _ ≤ (Q.card * m.choose j) * ((m + 3) * (m + 2) * (m + 1)) := Nat.mul_le_mul_right _ hred
      _ = Q.card * ((m + 3) * (m + 2) * (m + 1) * m.choose j) := by ring
      _ = (m + 3).choose (j + 3) * (Q.card * ((j + 3) * (j + 2) * (j + 1))) := by
          rw [hid]
          ring
  -- Replace the falling factorials by cubes, over the reals.
  have hcube : (r 3 N : ℝ) * ((m : ℝ) + 3) ^ 3 ≤ (Q.card : ℝ) * ((j : ℝ) + 3) ^ 3 := by
    have h : (r 3 N : ℝ) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1))
        ≤ (Q.card : ℝ) * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
      exact_mod_cast hfall
    have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have p1 : ((j : ℝ) + 2) * ((m : ℝ) + 3) ≤ ((j : ℝ) + 3) * ((m : ℝ) + 2) := by nlinarith
    have p2 : ((j : ℝ) + 1) * ((m : ℝ) + 3) ≤ ((j : ℝ) + 3) * ((m : ℝ) + 1) := by nlinarith
    have p := mul_le_mul p1 p2 (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
    have hpos : (0 : ℝ) < ((m : ℝ) + 2) * ((m : ℝ) + 1) :=
      mul_pos (by linarith) (by linarith)
    refine le_of_mul_le_mul_right ?_ hpos
    calc (r 3 N : ℝ) * ((m : ℝ) + 3) ^ 3 * (((m : ℝ) + 2) * ((m : ℝ) + 1))
        = ((r 3 N : ℝ) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1)))
            * ((m : ℝ) + 3) ^ 2 := by ring
      _ ≤ ((Q.card : ℝ) * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)))
            * ((m : ℝ) + 3) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = (Q.card : ℝ) * ((j : ℝ) + 3) * ((((j : ℝ) + 2) * ((m : ℝ) + 3))
            * (((j : ℝ) + 1) * ((m : ℝ) + 3))) := by ring
      _ ≤ (Q.card : ℝ) * ((j : ℝ) + 3) * ((((j : ℝ) + 3) * ((m : ℝ) + 2))
            * (((j : ℝ) + 3) * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left p (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      _ = (Q.card : ℝ) * ((j : ℝ) + 3) ^ 3 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by ring
  have hfinal : (A.card : ℝ) ^ 3 ≤ 64 * (L : ℝ) * N * (r 3 N : ℝ) ^ 2 := by
    have eA : (A.card : ℝ) = (m : ℝ) + 3 := by exact_mod_cast hm
    have ej : (j : ℝ) + 3 = 2 * (r 3 N : ℝ) := by exact_mod_cast hj.symm
    have rpos : (0 : ℝ) < (r 3 N : ℝ) := by exact_mod_cast hr1
    have hQR : (Q.card : ℝ) ≤ 8 * (L : ℝ) * N := by exact_mod_cast hQ
    rw [ej] at hcube
    rw [eA]
    refine le_of_mul_le_mul_left ?_ rpos
    calc (r 3 N : ℝ) * ((m : ℝ) + 3) ^ 3
        ≤ (Q.card : ℝ) * (2 * (r 3 N : ℝ)) ^ 3 := hcube
      _ ≤ (8 * (L : ℝ) * N) * (2 * (r 3 N : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right hQR (pow_nonneg (by linarith) 3)
      _ = (r 3 N : ℝ) * (64 * (L : ℝ) * N * (r 3 N : ℝ) ^ 2) := by ring
  have hnat : A.card ^ 3 ≤ 64 * L * N * r 3 N ^ 2 := by exact_mod_cast hfinal
  refine hnat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)))
  omega
