import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of `OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H1`. -/

open Finset

private lemma card_avoid_top_digit (Q : ℕ) (hQ : 2 ≤ Q) :
    ∀ s : ℕ,
      ((range (Q ^ s)).filter fun r => ∀ k < s, (r / Q ^ k) % Q ≠ Q - 1).card ≤ (Q - 1) ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    let S := (range (Q ^ (s + 1))).filter fun r => ∀ k < s + 1, (r / Q ^ k) % Q ≠ Q - 1
    let A := (range (Q ^ s)).filter fun r => ∀ k < s, (r / Q ^ k) % Q ≠ Q - 1
    have hQpos : 0 < Q := by omega
    have hinj : Set.InjOn (fun r => (r / Q, r % Q)) (S : Set ℕ) := by
      intro x _ y _ hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, h1, h2]
    have himg : S.image (fun r => (r / Q, r % Q)) ⊆ A ×ˢ range (Q - 1) := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      obtain ⟨hrlt, hrall⟩ := mem_filter.mp hr
      rw [mem_range] at hrlt
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hQpos]
        simpa [pow_succ] using hrlt
      · intro k hk
        have hstep := hrall (k + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hstep
      · have h0 := hrall 0 (by omega)
        simp only [pow_zero, Nat.div_one] at h0
        have hlt := Nat.mod_lt r hQpos
        omega
    calc
      S.card = (S.image (fun r => (r / Q, r % Q))).card := (card_image_of_injOn hinj).symm
      _ ≤ (A ×ˢ range (Q - 1)).card := card_le_card himg
      _ = A.card * (Q - 1) := by simp
      _ ≤ (Q - 1) ^ s * (Q - 1) := Nat.mul_le_mul_right _ ih
      _ = (Q - 1) ^ (s + 1) := by rw [pow_succ]

private lemma card_mod_eq_le (a N M r : ℕ) (hM : 0 < M) :
    ((range N).filter fun z => (a + z + 1) % M = r).card ≤ N / M + 1 := by
  let S := (range N).filter fun z => (a + z + 1) % M = r
  have hinj : Set.InjOn (fun z => z / M) (S : Set ℕ) := by
    have haux : ∀ x y, x ∈ S → y ∈ S → x ≤ y → x / M = y / M → x = y := by
      intro x y hx hy hle hdiv
      have hmx : (a + x + 1) % M = r := (mem_filter.mp hx).2
      have hmy : (a + y + 1) % M = r := (mem_filter.mp hy).2
      have hdvd : M ∣ y - x := by
        refine ⟨(a + y + 1) / M - (a + x + 1) / M, ?_⟩
        have h1 := Nat.div_add_mod (a + x + 1) M
        have h2 := Nat.div_add_mod (a + y + 1) M
        have hq : M * ((a + x + 1) / M) ≤ M * ((a + y + 1) / M) :=
          Nat.mul_le_mul_left M (Nat.div_le_div_right (by omega))
        rw [Nat.mul_sub]
        omega
      have hlt : y - x < M := by
        have h1 := Nat.div_add_mod x M
        have h2 := Nat.div_add_mod y M
        have h3 := Nat.mod_lt y hM
        rw [hdiv] at h1
        omega
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    intro x hx y hy hdiv
    rcases le_total x y with h | h
    · exact haux x y hx hy h hdiv
    · exact (haux y x hy hx h hdiv.symm).symm
  have himg : S.image (fun z => z / M) ⊆ range (N / M + 1) := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    have hzN : z < N := mem_range.mp (mem_filter.mp hz).1
    have hqle : z / M ≤ N / M := Nat.div_le_div_right hzN.le
    exact mem_range.mpr (by omega)
  calc
    S.card = (S.image (fun z => z / M)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (N / M + 1)).card := card_le_card himg
    _ = N / M + 1 := card_range _

private lemma carries_of_top_block {p h k m : ℕ} (hp : p.Prime)
    (htop : (m / (p ^ h) ^ k) % p ^ h = p ^ h - 1) :
    h ≤ m.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : m ≤ 2 * m) (Nat.lt_succ_self _)]
  let J := (range h).image (fun i => k * h + i + 1)
  have hJcard : J.card = h := by
    rw [card_image_of_injective _ (fun _ _ e => by omega), card_range]
  rw [← hJcard]
  apply card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  rw [mem_range] at hi
  let u := m / p ^ (k * h)
  have hu_top : u % p ^ h = p ^ h - 1 := by
    simpa [u, pow_mul, Nat.mul_comm] using htop
  have hpi_dvd : p ^ (i + 1) ∣ p ^ h := Nat.pow_dvd_pow p (by omega)
  have hu_sub : u % p ^ (i + 1) = p ^ (i + 1) - 1 := by
    rw [← Nat.mod_mod_of_dvd u hpi_dvd, hu_top]
    have hpow_eq : p ^ h = p ^ (i + 1) * p ^ (h - (i + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hqpos : 1 ≤ p ^ (h - (i + 1)) := Nat.one_le_pow _ _ hp.pos
    have hpi_pos : 1 ≤ p ^ (i + 1) := Nat.one_le_pow _ _ hp.pos
    have hdecomp : p ^ h - 1 = p ^ (i + 1) * (p ^ (h - (i + 1)) - 1) + (p ^ (i + 1) - 1) := by
      rw [hpow_eq, Nat.mul_sub, mul_one]
      have : p ^ (i + 1) ≤ p ^ (i + 1) * p ^ (h - (i + 1)) :=
        Nat.le_mul_of_pos_right _ hqpos
      omega
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm_rem : m % p ^ (k * h + i + 1) =
      p ^ (k * h) * (p ^ (i + 1) - 1) + m % p ^ (k * h) := by
    have h1 := Nat.div_add_mod m (p ^ (k * h))
    have h2 := Nat.div_add_mod u (p ^ (i + 1))
    rw [hu_sub] at h2
    have hpow_sum : p ^ (k * h + i + 1) = p ^ (k * h) * p ^ (i + 1) := by
      rw [← pow_add, Nat.add_assoc]
    have hm_eq : m = p ^ (k * h + i + 1) * (u / p ^ (i + 1)) +
        (p ^ (k * h) * (p ^ (i + 1) - 1) + m % p ^ (k * h)) := by
      have hu_mul : p ^ (k * h) * u =
          p ^ (k * h) * (p ^ (i + 1) * (u / p ^ (i + 1)) + (p ^ (i + 1) - 1)) :=
        congrArg (p ^ (k * h) * ·) h2.symm
      calc
        m = p ^ (k * h) * u + m % p ^ (k * h) := h1.symm
        _ = p ^ (k * h) * (p ^ (i + 1) * (u / p ^ (i + 1)) + (p ^ (i + 1) - 1)) +
              m % p ^ (k * h) := by rw [hu_mul]
        _ = p ^ (k * h + i + 1) * (u / p ^ (i + 1)) +
              (p ^ (k * h) * (p ^ (i + 1) - 1) + m % p ^ (k * h)) := by
            rw [hpow_sum]; ring
    have hrem_lt : p ^ (k * h) * (p ^ (i + 1) - 1) + m % p ^ (k * h) < p ^ (k * h + i + 1) := by
      have hmod_lt := Nat.mod_lt m (pow_pos hp.pos (k * h))
      have hpi_pos : 1 ≤ p ^ (i + 1) := Nat.one_le_pow _ _ hp.pos
      have hmul_eq : p ^ (k * h) * (p ^ (i + 1) - 1) + p ^ (k * h) = p ^ (k * h + i + 1) := by
        rw [hpow_sum, Nat.mul_sub, mul_one]
        have : p ^ (k * h) ≤ p ^ (k * h) * p ^ (i + 1) :=
          Nat.le_mul_of_pos_right _ hpi_pos
        omega
      omega
    conv_lhs => rw [hm_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hcarry : p ^ (k * h + i + 1) ≤ m % p ^ (k * h + i + 1) + m % p ^ (k * h + i + 1) := by
    have hpow_sum : p ^ (k * h + i + 1) = p ^ (k * h) * p ^ (i + 1) := by
      rw [← pow_add, Nat.add_assoc]
    have hp2 : 2 ≤ p ^ (i + 1) := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (i + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2sub : p ^ (i + 1) ≤ 2 * (p ^ (i + 1) - 1) := by omega
    have hmul := Nat.mul_le_mul_left (p ^ (k * h)) h2sub
    have hmul2 : p ^ (k * h) * (2 * (p ^ (i + 1) - 1)) =
        p ^ (k * h) * (p ^ (i + 1) - 1) + p ^ (k * h) * (p ^ (i + 1) - 1) := by ring
    rw [hm_rem, hpow_sum]
    exact (hmul.trans_eq hmul2).trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hle2m : p ^ (k * h + i + 1) ≤ 2 * m := by
    have := Nat.mod_le m (p ^ (k * h + i + 1))
    omega
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hle2m)
  · simpa only [show 2 * m - m = m by omega] using hcarry

private lemma single_prime_density {p C : ℕ} (hp : p.Prime) (hC : 0 < C) :
    ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
      C * ((range n).filter fun z =>
        (a + z + 1).centralBinom.factorization p < (a + z + 1).factorization p).card ≤ n := by
  let h := 4 * C
  let Q := p ^ h
  have hQ2 : 2 ≤ Q := by
    have hh : 1 ≤ h := by dsimp [h]; omega
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ h := Nat.pow_le_pow_right hp.pos hh
  have hQge : 4 * C ≤ Q := by
    calc 4 * C = h := rfl
      _ ≤ 2 ^ h := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ p ^ h := Nat.pow_le_pow_left hp.two_le h
  have hQpos : 0 < Q := by omega
  have hex_s : ∃ s : ℕ, 4 * C * (Q - 1) ^ s ≤ Q ^ s := by
    have hy1 : ((Q - 1 : ℕ) : ℝ) / (Q : ℝ) < 1 := by
      have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
      rw [div_lt_one hQR]
      exact_mod_cast (by omega : Q - 1 < Q)
    have hx : (0 : ℝ) < 1 / ((4 * C : ℕ) : ℝ) := by positivity
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hx hy1
    refine ⟨s, ?_⟩
    rw [div_pow] at hs
    have hQs_pos : (0 : ℝ) < (Q : ℝ) ^ s := pow_pos (by exact_mod_cast hQpos) s
    have h4_pos : (0 : ℝ) < ((4 * C : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hQs_pos h4_pos, one_mul] at hs
    have hcast : ((4 * C * (Q - 1) ^ s : ℕ) : ℝ) < ((Q ^ s : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_comm] using hs
    exact Nat.le_of_lt (by exact_mod_cast hcast)
  obtain ⟨s, hs⟩ := hex_s
  let M := Q ^ s
  have hMpos : 0 < M := pow_pos hQpos s
  refine ⟨max (4 * C) (4 * C * M), ?_⟩
  intro a n hn
  have hn1 : 4 * C ≤ n := (le_max_left _ _).trans hn
  have hn2 : 4 * C * M ≤ n := (le_max_right _ _).trans hn
  let Ep := (range n).filter fun z =>
    (a + z + 1).centralBinom.factorization p < (a + z + 1).factorization p
  let E1 := (range n).filter fun z => (a + z + 1) % Q = 0
  let E2 := (range n).filter fun z => ∀ k < s, ((a + z + 1) / Q ^ k) % Q ≠ Q - 1
  have hcov : Ep ⊆ E1 ∪ E2 := by
    intro z hz
    obtain ⟨hzn, hbad⟩ := mem_filter.mp hz
    by_cases h1 : (a + z + 1) % Q = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hzn, h1⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hzn, ?_⟩)
      intro k hk htop
      have hfac_lt : (a + z + 1).factorization p < h := by
        by_contra hge
        have hdvd : Q ∣ a + z + 1 :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega)
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      have hcar := carries_of_top_block hp htop
      omega
  have hE1 : 2 * C * E1.card ≤ n := by
    have hcard : E1.card ≤ n / Q + 1 := card_mod_eq_le a n Q 0 hQpos
    have hmul : 4 * C * (n / Q) ≤ n :=
      (Nat.mul_le_mul_right _ hQge).trans (Nat.mul_div_le n Q)
    have h4 : 4 * C * E1.card ≤ 2 * n := by
      have := Nat.mul_le_mul_left (4 * C) hcard
      linarith
    linarith
  have hE2 : 2 * C * E2.card ≤ n := by
    let BadR := (range M).filter fun r => ∀ k < s, (r / Q ^ k) % Q ≠ Q - 1
    have hBadR_card : BadR.card ≤ (Q - 1) ^ s := card_avoid_top_digit Q hQ2 s
    have hmap : ∀ z ∈ E2, (a + z + 1) % M ∈ BadR := by
      intro z hz
      have hno := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hMpos), ?_⟩
      intro k hk
      have hmod_eq : (((a + z + 1) % M) / Q ^ k) % Q = ((a + z + 1) / Q ^ k) % Q := by
        have hMsplit : M = Q ^ k * (Q * Q ^ (s - 1 - k)) := by
          dsimp only [M]
          rw [← pow_succ', ← pow_add]
          congr 1; omega
        have hdiv_mod := Nat.div_add_mod (a + z + 1) M
        have hdiv_eq : (a + z + 1) / Q ^ k =
            Q * (Q ^ (s - 1 - k) * ((a + z + 1) / M)) + ((a + z + 1) % M) / Q ^ k := by
          have h1 : a + z + 1 =
              Q ^ k * (Q * (Q ^ (s - 1 - k) * ((a + z + 1) / M))) + (a + z + 1) % M := by
            calc
              a + z + 1 = M * ((a + z + 1) / M) + (a + z + 1) % M := hdiv_mod.symm
              _ = Q ^ k * (Q * (Q ^ (s - 1 - k) * ((a + z + 1) / M))) + (a + z + 1) % M := by
                  rw [hMsplit]; ring
          conv_lhs => rw [h1]
          rw [Nat.mul_add_div (pow_pos hQpos k)]
        rw [hdiv_eq, Nat.mul_add_mod]
      rw [hmod_eq]
      exact hno k hk
    have hE2_le : E2.card ≤ BadR.card * (n / M + 1) := by
      calc
        E2.card = ∑ r ∈ BadR, (E2.filter fun z => (a + z + 1) % M = r).card :=
          card_eq_sum_card_fiberwise hmap
        _ ≤ ∑ r ∈ BadR, ((range n).filter fun z => (a + z + 1) % M = r).card :=
          sum_le_sum fun r _ => card_le_card (filter_subset_filter _ (filter_subset _ _))
        _ ≤ ∑ _r ∈ BadR, (n / M + 1) := sum_le_sum fun r _ => card_mod_eq_le a n M r hMpos
        _ = BadR.card * (n / M + 1) := by simp
    have hE2_le2 : E2.card ≤ (Q - 1) ^ s * (n / M) + (Q - 1) ^ s := by
      have := hE2_le.trans (Nat.mul_le_mul_right _ hBadR_card)
      linarith
    have hpart1 : 4 * C * ((Q - 1) ^ s * (n / M)) ≤ n := by
      calc
        4 * C * ((Q - 1) ^ s * (n / M))
            = (4 * C * (Q - 1) ^ s) * (n / M) := by ring
        _ ≤ M * (n / M) := Nat.mul_le_mul_right _ hs
        _ ≤ n := Nat.mul_div_le n M
    have hpart2 : 4 * C * (Q - 1) ^ s ≤ n := by
      have hqm : (Q - 1) ^ s ≤ M := Nat.pow_le_pow_left (Nat.sub_le Q 1) s
      exact (Nat.mul_le_mul_left (4 * C) hqm).trans hn2
    have h4 : 4 * C * E2.card ≤ 2 * n := by
      have := Nat.mul_le_mul_left (4 * C) hE2_le2
      linarith
    linarith
  have hEp_le : Ep.card ≤ E1.card + E2.card := (card_le_card hcov).trans (card_union_le _ _)
  have h2 : 2 * C * Ep.card ≤ 2 * n := by
    have := Nat.mul_le_mul_left (2 * C) hEp_le
    linarith
  change C * Ep.card ≤ n
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp k
  let C := max k 1
  have hC : 0 < C := by dsimp [C]; omega
  obtain ⟨N, hN⟩ := single_prime_density hp hC
  refine ⟨N, fun a n hn => ?_⟩
  let Ep := (range n).filter fun z =>
    (a + z + 1).centralBinom.factorization p < (a + z + 1).factorization p
  let E := Ep.image (fun z => a + z + 1)
  refine ⟨E, ?_, ?_⟩
  · have hle : E.card ≤ Ep.card := card_image_le
    have hkC : k ≤ C := le_max_left k 1
    calc
      k * E.card ≤ C * Ep.card := Nat.mul_le_mul hkC hle
      _ ≤ n := hN a n hn
  · intro m hm hbad
    obtain ⟨hlo, hhi⟩ := hm
    refine mem_image.mpr ⟨m - a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    simpa only [show a + (m - a - 1) + 1 = m by omega] using hbad
