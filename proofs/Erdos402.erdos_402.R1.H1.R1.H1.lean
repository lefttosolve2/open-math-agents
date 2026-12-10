import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1

namespace Erdos402R1H1R1H1

private lemma smooth23_eq {z : ℕ} (hz : z ≠ 0)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ≤ 3) :
    ∃ a b : ℕ, z = 2 ^ a * 3 ^ b := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz1 : z = 1
    · exact ⟨0, 0, by rw [hz1]; decide⟩
    · have hq : z.minFac.Prime := Nat.minFac_prime hz1
      have hqz : z.minFac ∣ z := Nat.minFac_dvd z
      have hq_le : z.minFac ≤ 3 := hs z.minFac hq hqz
      have hq_ge : 2 ≤ z.minFac := hq.two_le
      set q := z.minFac
      set z' := z / q
      have hqz_eq : z' * q = z := Nat.div_mul_cancel hqz
      have hz'_ne : z' ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hqz_eq
        exact hz hqz_eq.symm
      have hz'_lt : z' < z := by
        have hpos : 1 ≤ z' := Nat.pos_of_ne_zero hz'_ne
        nlinarith
      have hs' : ∀ r : ℕ, r.Prime → r ∣ z' → r ≤ 3 := by
        intro r hr hrd
        exact hs r hr (dvd_trans hrd ⟨q, hqz_eq.symm⟩)
      obtain ⟨a, b, hab⟩ := ih z' hz'_lt hz'_ne hs'
      have hq23 : q = 2 ∨ q = 3 := by omega
      rcases hq23 with h2 | h3
      · refine ⟨a + 1, b, ?_⟩
        rw [← hqz_eq, h2, hab, pow_succ']
        ring
      · refine ⟨a, b + 1, ?_⟩
        rw [← hqz_eq, h3, hab, pow_succ']
        ring

private lemma lt_two_pow (a : ℕ) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private lemma lt_three_pow (b : ℕ) : b < 3 ^ b := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ]; omega

private lemma three_mul_succ_le_two_pow {a : ℕ} (ha : 4 ≤ a) :
    3 * (a + 1) ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

private lemma six_mul_succ_le_three_pow {c : ℕ} (hc : 3 ≤ c) :
    6 * (c + 1) ≤ 3 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih => rw [pow_succ]; omega

private lemma sq_succ_le_two_pow {a : ℕ} (ha : 6 ≤ a) :
    (a + 1) ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ]
    have hstep : (a + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 * 2 := by rw [sq, sq]; nlinarith
    exact le_trans hstep (Nat.mul_le_mul_right 2 ih)

private lemma sq_succ_le_three_pow {c : ℕ} (hc : 3 ≤ c) :
    (c + 1) ^ 2 ≤ 3 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih =>
    rw [pow_succ]
    have hstep : (c + 1 + 1) ^ 2 ≤ (c + 1) ^ 2 * 3 := by rw [sq, sq]; nlinarith
    exact le_trans hstep (Nat.mul_le_mul_right 3 ih)

private lemma box_lt_of_ge13 {n A C : ℕ} (hn : 13 ≤ n) (hA : 2 ^ A < n) (hC : 3 ^ C < n) :
    (A + 1) * (C + 1) < n := by
  by_cases hC2 : C ≤ 2
  · by_cases hA3 : A ≤ 3
    · nlinarith
    · have hA4 : 4 ≤ A := by omega
      have h1 : (A + 1) * (C + 1) ≤ 3 * (A + 1) := by nlinarith
      exact lt_of_le_of_lt (le_trans h1 (three_mul_succ_le_two_pow hA4)) hA
  · have hC3 : 3 ≤ C := by omega
    by_cases hA5 : A ≤ 5
    · have h1 : (A + 1) * (C + 1) ≤ 6 * (C + 1) := by nlinarith
      exact lt_of_le_of_lt (le_trans h1 (six_mul_succ_le_three_pow hC3)) hC
    · have hA6 : 6 ≤ A := by omega
      have h1 : (A + 1) ^ 2 < n := lt_of_le_of_lt (sq_succ_le_two_pow hA6) hA
      have h2 : (C + 1) ^ 2 < n := lt_of_le_of_lt (sq_succ_le_three_pow hC3) hC
      have hprod : ((A + 1) * (C + 1)) ^ 2 < n ^ 2 := by
        calc ((A + 1) * (C + 1)) ^ 2 = (A + 1) ^ 2 * (C + 1) ^ 2 := by ring
          _ ≤ (A + 1) ^ 2 * n := Nat.mul_le_mul_left _ (le_of_lt h2)
          _ < n * n := Nat.mul_lt_mul_of_pos_right h1 (by omega)
          _ = n ^ 2 := by ring
      by_contra hge
      push_neg at hge
      have hsq : n ^ 2 ≤ ((A + 1) * (C + 1)) ^ 2 := Nat.pow_le_pow_left hge 2
      omega

private lemma inter_pair_card_le_one {B : Finset ℕ} {a b : ℕ}
    (hnot : ¬ (a ∈ B ∧ b ∈ B)) :
    (B ∩ ({a, b} : Finset ℕ)).card ≤ 1 := by
  by_cases ha : a ∈ B
  · have hb : b ∉ B := fun hb => hnot ⟨ha, hb⟩
    have hsub : B ∩ ({a, b} : Finset ℕ) ⊆ {a} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_singleton]
      rcases hx.2 with rfl | rfl
      · rfl
      · exact absurd hx.1 hb
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · have hsub : B ∩ ({a, b} : Finset ℕ) ⊆ {b} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_singleton]
      rcases hx.2 with rfl | rfl
      · exact absurd hx.1 ha
      · rfl
    exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma exists_not_dvd_of_gcd_one {B : Finset ℕ} (hgcd : B.gcd id = 1) {p : ℕ} (hp : 2 ≤ p) :
    ∃ u ∈ B, ¬ p ∣ u := by
  by_contra hall
  push_neg at hall
  have hdvd : p ∣ B.gcd id := Finset.dvd_gcd hall
  rw [hgcd] at hdvd
  have := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma smooth23_graham : OMA.R_Erdos402_erdos_402_R1_H1_R1.H1 := by
  intro B h0 hgcd hcard _hns hsmooth
  by_contra hcontra
  push_neg at hcontra
  obtain ⟨u, hu, hu2⟩ := exists_not_dvd_of_gcd_one hgcd (p := 2) (by decide)
  obtain ⟨v, hv, hv3⟩ := exists_not_dvd_of_gcd_one hgcd (p := 3) (by decide)
  have hu_ne : u ≠ 0 := fun h => h0 (h ▸ hu)
  have hv_ne : v ≠ 0 := fun h => h0 (h ▸ hv)
  obtain ⟨au, bu, hu_eq⟩ := smooth23_eq hu_ne (hsmooth u hu)
  obtain ⟨av, bv, hv_eq⟩ := smooth23_eq hv_ne (hsmooth v hv)
  have hau : au = 0 := by
    cases au with
    | zero => rfl
    | succ k =>
      exfalso
      apply hu2
      refine ⟨2 ^ k * 3 ^ bu, ?_⟩
      rw [hu_eq, pow_succ']
      ring
  have hbv : bv = 0 := by
    cases bv with
    | zero => rfl
    | succ k =>
      exfalso
      apply hv3
      refine ⟨2 ^ av * 3 ^ k, ?_⟩
      rw [hv_eq, pow_succ']
      ring
  have hu_pow : u = 3 ^ bu := by rw [hu_eq, hau, pow_zero, one_mul]
  have hv_pow : v = 2 ^ av := by rw [hv_eq, hbv, pow_zero, mul_one]
  have hrepr : ∀ x ∈ B, ∃ a b : ℕ, x = 2 ^ a * 3 ^ b ∧ 2 ^ a < B.card ∧ 3 ^ b < B.card := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h => h0 (h ▸ hx)
    obtain ⟨a, b, hx_eq⟩ := smooth23_eq hx_ne (hsmooth x hx)
    have h2a_lt : 2 ^ a < B.card := by
      have hd_x : x.gcd u ∣ 2 ^ a * 3 ^ b := by rw [← hx_eq]; exact Nat.gcd_dvd_left x u
      have hd_u : x.gcd u ∣ 3 ^ bu := by rw [← hu_pow]; exact Nat.gcd_dvd_right x u
      have hcop32 : Nat.Coprime (3 ^ bu) (2 ^ a) :=
        (by decide : Nat.Coprime 3 2).pow bu a
      have hcop_d : Nat.Coprime (x.gcd u) (2 ^ a) := hcop32.coprime_dvd_left hd_u
      have hd_3b : x.gcd u ∣ 3 ^ b := hcop_d.dvd_of_dvd_mul_left hd_x
      have hd_le : x.gcd u ≤ 3 ^ b := Nat.le_of_dvd (Nat.pow_pos (by decide)) hd_3b
      have hlt := hcontra x hx u hu
      have hlt' : 2 ^ a * 3 ^ b < x.gcd u * B.card := by linarith [hx_eq, hlt]
      have h3pos : 0 < 3 ^ b := Nat.pow_pos (by decide)
      nlinarith [hlt', hd_le, h3pos]
    have h3b_lt : 3 ^ b < B.card := by
      have hd_x : x.gcd v ∣ 3 ^ b * 2 ^ a := by
        rw [mul_comm, ← hx_eq]
        exact Nat.gcd_dvd_left x v
      have hd_v : x.gcd v ∣ 2 ^ av := by rw [← hv_pow]; exact Nat.gcd_dvd_right x v
      have hcop23 : Nat.Coprime (2 ^ av) (3 ^ b) :=
        (by decide : Nat.Coprime 2 3).pow av b
      have hcop_d : Nat.Coprime (x.gcd v) (3 ^ b) := hcop23.coprime_dvd_left hd_v
      have hd_2a : x.gcd v ∣ 2 ^ a := hcop_d.dvd_of_dvd_mul_left hd_x
      have hd_le : x.gcd v ≤ 2 ^ a := Nat.le_of_dvd (Nat.pow_pos (by decide)) hd_2a
      have hlt := hcontra x hx v hv
      have hlt' : 2 ^ a * 3 ^ b < x.gcd v * B.card := by linarith [hx_eq, hlt]
      have h2pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
      nlinarith [hlt', hd_le, h2pos]
    exact ⟨a, b, hx_eq, h2a_lt, h3b_lt⟩
  by_cases h13 : 13 ≤ B.card
  · set S2 : Finset ℕ := (Finset.range B.card).filter (fun a => 2 ^ a < B.card)
    set S3 : Finset ℕ := (Finset.range B.card).filter (fun b => 3 ^ b < B.card)
    have hS2_ne : S2.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp; omega⟩⟩
    have hS3_ne : S3.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp; omega⟩⟩
    set A := S2.max' hS2_ne
    set C := S3.max' hS3_ne
    have hA_lt : 2 ^ A < B.card := (Finset.mem_filter.mp (Finset.max'_mem S2 hS2_ne)).2
    have hC_lt : 3 ^ C < B.card := (Finset.mem_filter.mp (Finset.max'_mem S3 hS3_ne)).2
    have hsub_box : B ⊆ ((Finset.range (A + 1)) ×ˢ (Finset.range (C + 1))).image
        (fun p => 2 ^ p.1 * 3 ^ p.2) := by
      intro x hx
      obtain ⟨a, b, hx_eq, h2a, h3b⟩ := hrepr x hx
      have ha_mem : a ∈ S2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (lt_two_pow a) h2a), h2a⟩
      have hb_mem : b ∈ S3 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (lt_three_pow b) h3b), h3b⟩
      have ha_le : a ≤ A := Finset.le_max' S2 a ha_mem
      have hb_le : b ≤ C := Finset.le_max' S3 b hb_mem
      exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        hx_eq.symm⟩
    have hcard_box : B.card ≤ (A + 1) * (C + 1) := by
      calc B.card
          ≤ (((Finset.range (A + 1)) ×ˢ (Finset.range (C + 1))).image
              (fun p => 2 ^ p.1 * 3 ^ p.2)).card := Finset.card_le_card hsub_box
        _ ≤ ((Finset.range (A + 1)) ×ˢ (Finset.range (C + 1))).card := Finset.card_image_le
        _ = (A + 1) * (C + 1) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have hlt_box : (A + 1) * (C + 1) < B.card := box_lt_of_ge13 h13 hA_lt hC_lt
    omega
  · by_cases h10 : 10 ≤ B.card
    · let P1 : Finset ℕ := {1, 12}
      let P2 : Finset ℕ := {2, 24}
      let P3 : Finset ℕ := {3, 36}
      let R : Finset ℕ := {4, 6, 8, 9, 18, 72}
      have hsub12 : B ⊆ P1 ∪ P2 ∪ P3 ∪ R := by
        intro x hx
        obtain ⟨a, b, hx_eq, h2a, h3b⟩ := hrepr x hx
        have ha3 : a ≤ 3 := by
          by_contra ha4
          have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hb2 : b ≤ 2 := by
          by_contra hb3
          have : 3 ^ 3 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [hx_eq]
        dsimp only [P1, P2, P3, R]
        interval_cases a <;> interval_cases b <;> decide
      have hsub_inter : B ⊆ (B ∩ P1) ∪ (B ∩ P2) ∪ (B ∩ P3) ∪ (B ∩ R) := by
        intro x hx
        have hmem := hsub12 hx
        simp only [Finset.mem_union, Finset.mem_inter] at hmem ⊢
        tauto
      have hnot1 : ¬ (1 ∈ B ∧ 12 ∈ B) := by
        rintro ⟨h1, h12⟩
        have hlt := hcontra 12 h12 1 h1
        rw [show Nat.gcd 12 1 = 1 by decide] at hlt
        omega
      have hnot2 : ¬ (2 ∈ B ∧ 24 ∈ B) := by
        rintro ⟨h2, h24⟩
        have hlt := hcontra 24 h24 2 h2
        rw [show Nat.gcd 24 2 = 2 by decide] at hlt
        omega
      have hnot3 : ¬ (3 ∈ B ∧ 36 ∈ B) := by
        rintro ⟨h3, h36⟩
        have hlt := hcontra 36 h36 3 h3
        rw [show Nat.gcd 36 3 = 3 by decide] at hlt
        omega
      have hc1 : (B ∩ P1).card ≤ 1 := inter_pair_card_le_one hnot1
      have hc2 : (B ∩ P2).card ≤ 1 := inter_pair_card_le_one hnot2
      have hc3 : (B ∩ P3).card ≤ 1 := inter_pair_card_le_one hnot3
      have hcR : (B ∩ R).card ≤ 6 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by dsimp only [R]; decide)
      have h0' := Finset.card_le_card hsub_inter
      have h1' := Finset.card_union_le ((B ∩ P1) ∪ (B ∩ P2) ∪ (B ∩ P3)) (B ∩ R)
      have h2' := Finset.card_union_le ((B ∩ P1) ∪ (B ∩ P2)) (B ∩ P3)
      have h3' := Finset.card_union_le (B ∩ P1) (B ∩ P2)
      omega
    · by_cases h9 : B.card = 9
      · have hsub8 : B ⊆ ({1, 2, 4, 8, 3, 6, 12, 24} : Finset ℕ) := by
          intro x hx
          obtain ⟨a, b, hx_eq, h2a, h3b⟩ := hrepr x hx
          have ha3 : a ≤ 3 := by
            by_contra ha4
            have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hb1 : b ≤ 1 := by
            by_contra hb2
            have : 3 ^ 2 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [hx_eq]
          interval_cases a <;> interval_cases b <;> decide
        have hle : B.card ≤ 8 :=
          le_trans (Finset.card_le_card hsub8) (by decide)
        omega
      · have hsub6 : B ⊆ ({1, 2, 4, 3, 6, 12} : Finset ℕ) := by
          intro x hx
          obtain ⟨a, b, hx_eq, h2a, h3b⟩ := hrepr x hx
          have ha2 : a ≤ 2 := by
            by_contra ha3
            have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hb1 : b ≤ 1 := by
            by_contra hb2
            have : 3 ^ 2 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [hx_eq]
          interval_cases a <;> interval_cases b <;> decide
        have hle : B.card ≤ 6 :=
          le_trans (Finset.card_le_card hsub6) (by decide)
        omega

end Erdos402R1H1R1H1

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H1_R1.H1 :=
  Erdos402R1H1R1H1.smooth23_graham
