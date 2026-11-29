import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H1.R2
-- Credit: @josusanmartin
-- Every subset A of [1, n] has at most r3(n) + T(A) elements by deleting one point per progression, and averaging this over all subsets of S of size 2 r3(n) gives T(S) at least |S|^3 / (8 r3(n)^2).

open Erdos142

-- adapted from bank24.py (ap_free_fiber)
lemma oma_w31_free_of_noap (k : ℕ) (hk : 2 ≤ k) (S : Set ℕ)
    (h : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k → b + i * e ∈ S) : S.IsAPOfLengthFree k := by
  intro t ht hap
  exfalso
  obtain ⟨a, d, hc, he⟩ := hap
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : t = {a} := by
      rw [he]; ext x; simp only [smul_zero, add_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
    rw [this] at hc
    change Set.encard {a} = _ at hc
    rw [Set.encard_singleton] at hc
    have : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [this, Nat.cast_inj] at hc
    omega
  · apply h
    refine ⟨a, d, hd, fun i hi => ht ?_⟩
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

lemma oma_w31_le_r (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (h : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < 3 → b + i * e ∈ A) : A.card ≤ r 3 n := by
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro m ⟨S, hS', _, rfl⟩
    simpa using Finset.card_le_card hS'
  · exact ⟨A, hA, oma_w31_free_of_noap 3 (by omega) _ (by simpa using h), rfl⟩

lemma oma_w31_del (n : ℕ) : ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
    A.card ≤ r 3 n + ((A ×ˢ Finset.Icc 1 n).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card := by
  intro k
  induction k with
  | zero => intro A _ hk; omega
  | succ k ih =>
    intro A hA hk
    by_cases hap : ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < 3 → b + i * e ∈ A
    · obtain ⟨b, e, he, hi⟩ := hap
      have h0 := hi 0 (by omega)
      have h1 := hi 1 (by omega)
      have h2 := hi 2 (by omega)
      simp only [zero_mul, add_zero, one_mul] at h0 h1 h2
      have hb := Finset.mem_Icc.mp (hA h0)
      have hb2 := Finset.mem_Icc.mp (hA h2)
      have hmem : (b, e) ∈ (A ×ˢ Finset.Icc 1 n).filter
          (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h1, h2⟩
      have hsub : ((A.erase b) ×ˢ Finset.Icc 1 n).filter
          (fun p => p.1 + p.2 ∈ A.erase b ∧ p.1 + 2 * p.2 ∈ A.erase b) ⊆
          ((A ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).erase (b, e) := by
        intro q hq
        obtain ⟨hq1, hq2, hq3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqa, hqb⟩ := Finset.mem_product.mp hq1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_of_mem_erase hqa, hqb⟩, Finset.mem_of_mem_erase hq2, Finset.mem_of_mem_erase hq3⟩⟩
        rintro rfl
        exact (Finset.mem_erase.mp hqa).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hc
      have ih' := ih (A.erase b) ((Finset.erase_subset b A).trans hA)
        (by rw [Finset.card_erase_of_mem h0]; omega)
      rw [Finset.card_erase_of_mem h0] at ih'
      have hpos : 0 < ((A ×ˢ Finset.Icc 1 n).filter
          (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · have := oma_w31_le_r n A hA hap
      omega

lemma oma_w31_sup_count (S U : Finset ℕ) (m : ℕ) (hU : U ⊆ S) (h3 : U.card = 3) :
    ((S.powersetCard m).filter (fun A => U ⊆ A)).card ≤ (S.card - 3).choose (m - 3) := by
  have : ((S.powersetCard m).filter (fun A => U ⊆ A)).card ≤ ((S \ U).powersetCard (m - 3)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A \ U)
    · intro A hA
      try simp only [Finset.mem_coe] at hA ⊢
      obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAS, hAm⟩ := Finset.mem_powersetCard.mp hA1
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hAS (le_refl U), ?_⟩
      rw [Finset.card_sdiff_of_subset hA2, hAm, h3]
    · intro A hA B hB hAB
      have hA2 := (Finset.mem_filter.mp hA).2
      have hB2 := (Finset.mem_filter.mp hB).2
      have e : A \ U = B \ U := hAB
      rw [← Finset.sdiff_union_of_subset hA2, ← Finset.sdiff_union_of_subset hB2, e]
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hU, h3] at this
  exact this

lemma oma_w31_choose3 (s m : ℕ) : (s + 3).choose (m + 3) * ((m + 3) * (m + 2) * (m + 1)) =
    (s + 3) * (s + 2) * (s + 1) * s.choose m := by
  have a := Nat.add_one_mul_choose_eq (s + 2) (m + 2)
  have b := Nat.add_one_mul_choose_eq (s + 1) (m + 1)
  have c := Nat.add_one_mul_choose_eq s m
  calc (s + 3).choose (m + 3) * ((m + 3) * (m + 2) * (m + 1))
      = ((s + 2 + 1).choose (m + 2 + 1) * (m + 2 + 1)) * (m + 2) * (m + 1) := by ring_nf
    _ = (s + 2 + 1) * ((s + 1 + 1).choose (m + 1 + 1) * (m + 1 + 1)) * (m + 1) := by rw [← a]; ring
    _ = (s + 2 + 1) * (s + 1 + 1) * ((s + 1).choose (m + 1) * (m + 1)) := by rw [← b]; ring
    _ = (s + 3) * (s + 2) * (s + 1) * s.choose m := by rw [← c]; ring

lemma oma_w31_varn (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) (G : Finset (ℕ × ℕ))
    (hG : ∀ q, q ∈ G ↔ q ∈ S ×ˢ Finset.Icc 1 n ∧ q.1 + q.2 ∈ S ∧ q.1 + 2 * q.2 ∈ S) :
    S.card ^ 3 ≤ 64 * max S.card G.card * (r 3 n) ^ 2 := by
  set s := S.card with hs
  set R := r 3 n with hR
  -- small subsets are AP-free
  have hsmall : ∀ A ⊆ S, A.card ≤ 2 → A.card ≤ R := by
    intro A hA h2
    apply oma_w31_le_r n A (hA.trans hS)
    rintro ⟨b, e, he, hi⟩
    have h0 := hi 0 (by omega)
    have h1 := hi 1 (by omega)
    have h2' := hi 2 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1 h2'
    have : ({b, b + e, b + 2 * e} : Finset ℕ) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at hc
    omega
  by_cases hsR : s ≤ 2 * R
  · have : s ^ 3 ≤ 64 * s * R ^ 2 := by
      have h1 : s * s ≤ (2 * R) * (2 * R) := Nat.mul_le_mul hsR hsR
      calc s ^ 3 = s * (s * s) := by ring
        _ ≤ s * ((2 * R) * (2 * R)) := Nat.mul_le_mul_left _ h1
        _ ≤ 64 * s * R ^ 2 := by nlinarith
    calc s ^ 3 ≤ 64 * s * R ^ 2 := this
      _ ≤ 64 * max s G.card * R ^ 2 := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact le_max_left _ _
  push_neg at hsR
  have hR1 : 1 ≤ R := by
    obtain ⟨A, hA, hA2⟩ := Finset.exists_subset_card_eq (show 1 ≤ S.card by omega)
    have := hsmall A hA (by omega)
    omega
  have hR2 : 2 ≤ R := by
    obtain ⟨A, hA, hA2⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
    have := hsmall A hA (by omega)
    omega
  set m := 2 * R with hm
  let P := S.powersetCard m
  let GA : Finset ℕ → Finset (ℕ × ℕ) := fun A => (A ×ˢ Finset.Icc 1 n).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  have hdel : ∀ A ∈ P, m ≤ R + (GA A).card := by
    intro A hA
    obtain ⟨hAS, hAm⟩ := Finset.mem_powersetCard.mp hA
    have := oma_w31_del n A.card A (hAS.trans hS) rfl
    rw [hAm] at this
    exact this
  have hGA : ∀ A ∈ P, GA A ⊆ G := by
    intro A hA q hq
    obtain ⟨hAS, _⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hq1, hq2, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqa, hqb⟩ := Finset.mem_product.mp hq1
    exact (hG q).mpr ⟨Finset.mem_product.mpr ⟨hAS hqa, hqb⟩, hAS hq2, hAS hq3⟩
  have hcnt : ∀ q ∈ G, (P.filter (fun A => q ∈ GA A)).card ≤ (s - 3).choose (m - 3) := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := (hG q).mp hq
    obtain ⟨hqa, hqb⟩ := Finset.mem_product.mp hq1
    have hd := (Finset.mem_Icc.mp hqb).1
    let U : Finset ℕ := {q.1, q.1 + q.2, q.1 + 2 * q.2}
    have hU : U ⊆ S := by
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hU3 : U.card = 3 := by
      simp only [U]
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    refine le_trans (Finset.card_le_card ?_) (oma_w31_sup_count S U m hU hU3)
    intro A hA
    obtain ⟨hAP, hqA⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨hAP, ?_⟩
    obtain ⟨hq1', hq2', hq3'⟩ := Finset.mem_filter.mp hqA
    have hqa' := (Finset.mem_product.mp hq1').1
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsum1 : P.card * m ≤ P.card * R + ∑ A ∈ P, (GA A).card := by
    have := Finset.sum_le_sum hdel
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at this
    linarith
  have hsum2 : ∑ A ∈ P, (GA A).card ≤ G.card * (s - 3).choose (m - 3) := by
    calc ∑ A ∈ P, (GA A).card = ∑ A ∈ P, ∑ q ∈ G, if q ∈ GA A then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [Finset.sum_boole]
          simp only [Nat.cast_id]
          congr 1
          ext q
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨hGA A hA h, h⟩
          · intro h; exact h.2
      _ = ∑ q ∈ G, ∑ A ∈ P, if q ∈ GA A then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ G, (P.filter (fun A => q ∈ GA A)).card := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_boole]
          simp
      _ ≤ ∑ q ∈ G, (s - 3).choose (m - 3) := Finset.sum_le_sum hcnt
      _ = G.card * (s - 3).choose (m - 3) := by rw [Finset.sum_const, smul_eq_mul]
  have hPc : P.card = s.choose m := by simp [P, Finset.card_powersetCard, hs]
  obtain ⟨s', hs'⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  have hid : s.choose m * ((m' + 3) * (m' + 2) * (m' + 1)) = (s' + 3) * (s' + 2) * (s' + 1) * s'.choose m' := by
    rw [hs', hm']; exact oma_w31_choose3 s' m'
  have e1 : s - 3 = s' := by omega
  have e2 : m - 3 = m' := by omega
  rw [e1, e2] at hsum2
  rw [hPc] at hsum1
  have hCpos : 0 < s'.choose m' := Nat.choose_pos (by omega)
  -- C(s,m) * R ≤ |G| * C'
  have key1 : s.choose m * R ≤ G.card * s'.choose m' := by
    have : m = 2 * R := hm
    nlinarith
  -- multiply by m(m-1)(m-2)
  have key2 : (s + 0) * (s - 1) * (s - 2) * s'.choose m' * R ≤
      G.card * s'.choose m' * ((m' + 3) * (m' + 2) * (m' + 1)) := by
    have e3 : (s + 0) * (s - 1) * (s - 2) = (s' + 3) * (s' + 2) * (s' + 1) := by
      rw [hs']; simp only [add_zero]
      rw [show s' + 3 - 1 = s' + 2 by omega, show s' + 3 - 2 = s' + 1 by omega]
    rw [e3, ← hid]
    calc s.choose m * ((m' + 3) * (m' + 2) * (m' + 1)) * R
        = (s.choose m * R) * ((m' + 3) * (m' + 2) * (m' + 1)) := by ring
      _ ≤ (G.card * s'.choose m') * ((m' + 3) * (m' + 2) * (m' + 1)) :=
          Nat.mul_le_mul_right _ key1
  have key3 : (s + 0) * (s - 1) * (s - 2) * R ≤ G.card * ((m' + 3) * (m' + 2) * (m' + 1)) := by
    have : (s + 0) * (s - 1) * (s - 2) * R * s'.choose m' ≤
        G.card * ((m' + 3) * (m' + 2) * (m' + 1)) * s'.choose m' := by
      calc (s + 0) * (s - 1) * (s - 2) * R * s'.choose m' =
          (s + 0) * (s - 1) * (s - 2) * s'.choose m' * R := by ring
        _ ≤ G.card * s'.choose m' * ((m' + 3) * (m' + 2) * (m' + 1)) := key2
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hCpos
  have hm3 : (m' + 3) * (m' + 2) * (m' + 1) ≤ 8 * R ^ 3 := by
    have : m' + 3 = 2 * R := by omega
    have h1 : (m' + 3) * (m' + 2) * (m' + 1) ≤ (m' + 3) * (m' + 3) * (m' + 3) := by
      apply Nat.mul_le_mul; apply Nat.mul_le_mul <;> omega; omega
    calc (m' + 3) * (m' + 2) * (m' + 1) ≤ (m' + 3) * (m' + 3) * (m' + 3) := h1
      _ = (2 * R) * (2 * R) * (2 * R) := by rw [this]
      _ = 8 * R ^ 3 := by ring
  have key4 : (s' + 3) * (s' + 2) * (s' + 1) ≤ 8 * G.card * R ^ 2 := by
    have e3 : (s + 0) * (s - 1) * (s - 2) = (s' + 3) * (s' + 2) * (s' + 1) := by
      rw [hs']; simp only [add_zero]
      rw [show s' + 3 - 1 = s' + 2 by omega, show s' + 3 - 2 = s' + 1 by omega]
    rw [e3] at key3
    have : (s' + 3) * (s' + 2) * (s' + 1) * R ≤ 8 * G.card * R ^ 2 * R := by
      calc (s' + 3) * (s' + 2) * (s' + 1) * R ≤ G.card * ((m' + 3) * (m' + 2) * (m' + 1)) := key3
        _ ≤ G.card * (8 * R ^ 3) := Nat.mul_le_mul_left _ hm3
        _ = 8 * G.card * R ^ 2 * R := by ring
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have key5 : s ^ 3 ≤ 64 * G.card * R ^ 2 := by
    have h8 : (s' + 3) ^ 3 ≤ 8 * ((s' + 3) * (s' + 2) * (s' + 1)) := by
      have h9 : (s' + 3) * (s' + 3) ≤ 8 * ((s' + 2) * (s' + 1)) := by nlinarith
      calc (s' + 3) ^ 3 = (s' + 3) * ((s' + 3) * (s' + 3)) := by ring
        _ ≤ (s' + 3) * (8 * ((s' + 2) * (s' + 1))) := Nat.mul_le_mul_left _ h9
        _ = 8 * ((s' + 3) * (s' + 2) * (s' + 1)) := by ring
    rw [hs']
    calc (s' + 3) ^ 3 ≤ 8 * ((s' + 3) * (s' + 2) * (s' + 1)) := h8
      _ ≤ 8 * (8 * G.card * R ^ 2) := Nat.mul_le_mul_left _ key4
      _ = 64 * G.card * R ^ 2 := by ring
  calc s ^ 3 ≤ 64 * G.card * R ^ 2 := key5
    _ ≤ 64 * max s G.card * R ^ 2 := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact le_max_right _ _

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R2.H1 := by
  intro n S _ hS
  exact oma_w31_varn n S hS _ (fun q => Finset.mem_filter)
