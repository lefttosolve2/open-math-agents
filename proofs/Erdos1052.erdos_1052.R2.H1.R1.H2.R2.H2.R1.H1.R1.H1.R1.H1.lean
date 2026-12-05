import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Helpers

lemma oaia {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) + 1 / (b : ℚ) ≤ 1 + 1 / (a : ℚ) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hb' : (0 : ℚ) < b := lt_of_lt_of_le ha' hab'
  have hdiv : (1 : ℚ) / (b : ℚ) ≤ 1 / (a : ℚ) := one_div_le_one_div_of_le ha' hab'
  linarith

lemma pinv : ∀ (L : List ℕ) (T : Finset ℕ),
    T.card ≤ L.length →
    (∀ a ∈ L, 0 < a) →
    (∀ x ∈ T, ∀ i (hi : i < L.length), x < L[i] → x ∈ L.take i) →
    ∏ x ∈ T, ((1 : ℚ) + 1 / (x : ℚ)) ≤
      ((L.take T.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod
  | [], T, hcard, _, _ => by
      have h0 : T = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
      simp [h0]
  | a :: rest, T, hcard, hpos, hcov => by
      by_cases hne : T.Nonempty
      · set m := T.min' hne
        have hmT : m ∈ T := Finset.min'_mem T hne
        have ha_pos : 0 < a := hpos a (by simp)
        have ham : a ≤ m := by
          by_contra hlt
          have hlt' : m < a := Nat.lt_of_not_ge hlt
          have hmem := hcov m hmT 0 (by simp) (by simpa using hlt')
          simp at hmem
        have hstep : (1 : ℚ) + 1 / (m : ℚ) ≤ 1 + 1 / (a : ℚ) := oaia ha_pos ham
        have hcard' : (T.erase m).card ≤ rest.length := by
          rw [Finset.card_erase_of_mem hmT]
          simp only [List.length_cons] at hcard
          omega
        have hpos' : ∀ b ∈ rest, 0 < b := fun b hb => hpos b (by simp [hb])
        have hcov' : ∀ x ∈ T.erase m, ∀ i (hi : i < rest.length), x < rest[i] → x ∈ rest.take i := by
          intro x hx i hi hxlt
          have hxT : x ∈ T := Finset.mem_of_mem_erase hx
          have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
          have hle : m ≤ x := Finset.min'_le T x hxT
          have hax : a < x := by omega
          have hmem := hcov x hxT (i + 1) (by simp; omega) (by simpa using hxlt)
          simp only [List.take_succ_cons, List.mem_cons] at hmem
          exact hmem.resolve_left (by omega)
        have ih := pinv rest (T.erase m) hcard' hpos' hcov'
        have hcard_eq : T.card = (T.erase m).card + 1 := by
          rw [Finset.card_erase_of_mem hmT]
          have hposT : 0 < T.card := Finset.card_pos.mpr hne
          omega
        have hnn1 : 0 ≤ (1 : ℚ) + 1 / (m : ℚ) := by positivity
        have hnn2 : 0 ≤ ∏ x ∈ T.erase m, ((1 : ℚ) + 1 / (x : ℚ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        have hnn3 : 0 ≤ (1 : ℚ) + 1 / (a : ℚ) := by positivity
        rw [← Finset.mul_prod_erase T _ hmT, hcard_eq, List.take_succ_cons, List.map_cons,
          List.prod_cons]
        calc ((1 : ℚ) + 1 / (m : ℚ)) * ∏ x ∈ T.erase m, ((1 : ℚ) + 1 / (x : ℚ))
            ≤ ((1 : ℚ) + 1 / (a : ℚ)) * ∏ x ∈ T.erase m, ((1 : ℚ) + 1 / (x : ℚ)) :=
              mul_le_mul_of_nonneg_right hstep hnn2
          _ ≤ ((1 : ℚ) + 1 / (a : ℚ)) *
                ((rest.take (T.erase m).card).map (fun k : ℕ => (1 : ℚ) + 1 / (k : ℚ))).prod :=
              mul_le_mul_of_nonneg_left ih hnn3
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]

lemma bg {B : ℕ} {T : Finset ℕ} {L : List ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hT : ∀ p ∈ T, p.Prime ∧ P p) (hcard : T.card ≤ L.length)
    (hpos : ∀ m ∈ L, 0 < m) (hmax : ∀ k (hk : k < L.length), L[k] ≤ B)
    (hc : ∀ y : Fin B, ∀ k : Fin L.length, y.val.Prime → P y.val →
      y.val < L[k.val] → y.val ∈ L.take k.val) :
    ∏ p ∈ T, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      ((L.take T.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
  apply pinv L T hcard hpos
  intro x hx i hi hxlt
  have hxB : x < B := by have := hmax i hi; omega
  exact hc ⟨x, hxB⟩ ⟨i, hi⟩ (hT x hx).1 (hT x hx).2 hxlt

lemma bs1 {S1 : Finset ℕ} (hS1 : ∀ p ∈ S1, p.Prime ∧ p % 4 = 1) (hcard : S1.card ≤ 6) :
    ∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      (([5, 13, 17, 29, 37, 41].take S1.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
  have hc : ∀ y : Fin 41, ∀ k : Fin 6, y.val.Prime → y.val % 4 = 1 →
      y.val < ([5, 13, 17, 29, 37, 41] : List ℕ)[k.val] →
      y.val ∈ ([5, 13, 17, 29, 37, 41] : List ℕ).take k.val := by decide
  exact bg (B := 41) _ hS1 hcard (by decide) (by decide) hc

lemma bs2 {S2 : Finset ℕ} (hS2 : ∀ p ∈ S2, p.Prime ∧ p % 8 = 3) (hcard : S2.card ≤ 3) :
    ∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      (([3, 11, 19].take S2.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
  have hc : ∀ y : Fin 19, ∀ k : Fin 3, y.val.Prime → y.val % 8 = 3 →
      y.val < ([3, 11, 19] : List ℕ)[k.val] →
      y.val ∈ ([3, 11, 19] : List ℕ).take k.val := by decide
  exact bg (B := 19) _ hS2 hcard (by decide) (by decide) hc

lemma bs23 {S2 : Finset ℕ} (hS2 : ∀ p ∈ S2, p.Prime ∧ p % 8 = 3 ∧ p ≠ 3) (hcard : S2.card ≤ 3) :
    ∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      (([11, 19, 43].take S2.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
  have hc : ∀ y : Fin 43, ∀ k : Fin 3, y.val.Prime → y.val % 8 = 3 ∧ y.val ≠ 3 →
      y.val < ([11, 19, 43] : List ℕ)[k.val] →
      y.val ∈ ([11, 19, 43] : List ℕ).take k.val := by decide
  exact bg (B := 43) _ hS2 hcard (by decide) (by decide) hc

lemma bs3 {S3 : Finset ℕ} (hS3 : ∀ p ∈ S3, p.Prime ∧ p % 8 = 7) (hcard : S3.card ≤ 2) :
    ∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      (([7, 23].take S3.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
  have hc : ∀ y : Fin 23, ∀ k : Fin 2, y.val.Prime → y.val % 8 = 7 →
      y.val < ([7, 23] : List ℕ)[k.val] →
      y.val ∈ ([7, 23] : List ℕ).take k.val := by decide
  exact bg (B := 23) _ hS3 hcard (by decide) (by decide) hc

lemma br5 {R5 : Finset ℕ} {e : ℕ → ℕ}
    (hR5 : ∀ q ∈ R5, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) (hpos : 1 ≤ R5.card) :
    ∏ q ∈ R5, ((1 : ℚ) + 1 / (q : ℚ) ^ (e q)) ≤ (26 / 25 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1) := by
  have hstep1 : ∀ q ∈ R5, ((1 : ℚ) + 1 / (q : ℚ) ^ (e q)) ≤ 1 + 1 / ((q : ℚ) ^ 2) := by
    intro q hq
    obtain ⟨hqp, hq5, hqe⟩ := hR5 q hq
    have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ (e q) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) hqe
    have hq2pos : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
    linarith [one_div_le_one_div_of_le hq2pos hpow]
  have hprod1 : ∏ q ∈ R5, ((1 : ℚ) + 1 / (q : ℚ) ^ (e q)) ≤
      ∏ q ∈ R5, ((1 : ℚ) + 1 / ((q : ℚ) ^ 2)) :=
    Finset.prod_le_prod (fun _ _ => by positivity) hstep1
  have hq7 : ∀ q ∈ R5, q ≠ 5 → ((1 : ℚ) + 1 / ((q : ℚ) ^ 2)) ≤ 50 / 49 := by
    intro q hq hq5ne
    obtain ⟨hqp, hq5, _⟩ := hR5 q hq
    have hq7' : 7 ≤ q := by
      have : q ≠ 6 := fun h => by subst h; exact absurd hqp (by decide)
      omega
    have h49 : (49 : ℚ) ≤ (q : ℚ) ^ 2 := by
      have : (7 : ℚ) ≤ q := by exact_mod_cast hq7'
      nlinarith
    have hdiv : (1 : ℚ) / ((q : ℚ) ^ 2) ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) h49
    linarith
  by_cases h5 : 5 ∈ R5
  · rw [← Finset.mul_prod_erase R5 (fun q => (1 : ℚ) + 1 / ((q : ℚ) ^ 2)) h5] at hprod1
    have hrest : ∏ q ∈ R5.erase 5, ((1 : ℚ) + 1 / ((q : ℚ) ^ 2)) ≤
        ∏ _q ∈ R5.erase 5, (50 / 49 : ℚ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq =>
        hq7 q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)
    rw [Finset.prod_const, Finset.card_erase_of_mem h5] at hrest
    have h5val : (1 : ℚ) + 1 / ((5 : ℕ) : ℚ) ^ 2 = 26 / 25 := by norm_num
    rw [h5val] at hprod1
    exact hprod1.trans (mul_le_mul_of_nonneg_left hrest (by norm_num))
  · have hrest : ∏ q ∈ R5, ((1 : ℚ) + 1 / ((q : ℚ) ^ 2)) ≤ ∏ _q ∈ R5, (50 / 49 : ℚ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq =>
        hq7 q hq (fun h => h5 (h ▸ hq)))
    rw [Finset.prod_const] at hrest
    have hz41 : (50 / 49 : ℚ) ^ R5.card = (50 / 49 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1) := by
      have : R5.card = (R5.card - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hz41] at hrest
    have hle : (50 / 49 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1) ≤
        (26 / 25 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hprod1.trans (hrest.trans hle)

def ubnd (a r3 r5 s1 s2 s3 : ℕ) : ℚ :=
  ((1 : ℚ) + 1 / (2 : ℚ) ^ a) *
  ((10 / 9 : ℚ) ^ r3) *
  ((26 / 25 : ℚ) * (50 / 49 : ℚ) ^ (r5 - 1)) *
  (([5, 13, 17, 29, 37, 41].take s1).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod *
  (((if r3 = 1 then [11, 19, 43] else [3, 11, 19]).take s2).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod *
  (([7, 23].take s3).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod

def rmul (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.1, x.2 * y.2)

def rpw (x : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => rmul x (rpw x k)

def lrp : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | m :: ms => rmul (m + 1, m) (lrp ms)

lemma rpov (a b k : ℕ) (hb : 0 < b) :
    ((rpw (a, b) k).1 : ℚ) / (rpw (a, b) k).2 = ((a : ℚ) / b) ^ k ∧
    0 < (rpw (a, b) k).2 := by
  induction k with
  | zero => simp [rpw]
  | succ k ih =>
    obtain ⟨hval, hpos⟩ := ih
    simp only [rpw, rmul, Nat.cast_mul, pow_succ']
    refine ⟨?_, Nat.mul_pos hb hpos⟩
    rw [mul_div_mul_comm, hval]

lemma lrpv : ∀ (L : List ℕ), (∀ m ∈ L, 0 < m) →
    ((lrp L).1 : ℚ) / (lrp L).2 =
      (L.map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod ∧
    0 < (lrp L).2
  | [], _ => by simp [lrp]
  | m :: ms, hpos => by
    have hm : 0 < m := hpos m (by simp)
    obtain ⟨hval, hms⟩ := lrpv ms (fun x hx => hpos x (by simp [hx]))
    simp only [lrp, rmul, Nat.cast_mul, List.map_cons, List.prod_cons]
    refine ⟨?_, Nat.mul_pos hm hms⟩
    rw [mul_div_mul_comm, hval]
    congr 1
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast; field_simp

def ubp (a r3 r5 s1 s2 s3 : ℕ) : ℕ × ℕ :=
  rmul (rmul (rmul (rmul (rmul
    (2 ^ a + 1, 2 ^ a)
    (rpw (10, 9) r3))
    (rmul (26, 25) (rpw (50, 49) (r5 - 1))))
    (lrp ([5, 13, 17, 29, 37, 41].take s1)))
    (lrp ((if r3 = 1 then [11, 19, 43] else [3, 11, 19]).take s2)))
    (lrp ([7, 23].take s3))

lemma tp {L : List ℕ} (h : ∀ m ∈ L, 0 < m) (s : ℕ) : ∀ m ∈ L.take s, 0 < m :=
  fun m hm => h m (List.mem_of_mem_take hm)

lemma ubv (a r3 r5 s1 s2 s3 : ℕ) :
    ((ubp a r3 r5 s1 s2 s3).1 : ℚ) / (ubp a r3 r5 s1 s2 s3).2 =
      ubnd a r3 r5 s1 s2 s3 ∧
    0 < (ubp a r3 r5 s1 s2 s3).2 := by
  have h1 := rpov 10 9 r3 (by decide)
  have h2 := rpov 50 49 (r5 - 1) (by decide)
  have h3 := lrpv ([5, 13, 17, 29, 37, 41].take s1) (tp (by decide) s1)
  have h4 := lrpv ((if r3 = 1 then [11, 19, 43] else [3, 11, 19]).take s2)
    (tp (by split_ifs <;> decide) s2)
  have h5 := lrpv ([7, 23].take s3) (tp (by decide) s3)
  have h0 : ((2 ^ a + 1 : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ) = (1 : ℚ) + 1 / (2 : ℚ) ^ a := by
    have h2pos : (2 : ℚ) ^ a ≠ 0 := by positivity
    push_cast; field_simp
  have h26 : ((26 : ℕ) : ℚ) / ((25 : ℕ) : ℚ) = (26 / 25 : ℚ) := by norm_num
  simp only [ubp, rmul, Nat.cast_mul, ubnd]
  refine ⟨?_, ?_⟩
  · repeat rw [mul_div_mul_comm]
    rw [h0, h1.1, h26, h2.1, h3.1, h4.1, h5.1]
    simp only [Nat.cast_ofNat]
  · have h2p : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h2p h1.2)
      (Nat.mul_pos (by decide) h2.2)) h3.2) h4.2) h5.2

lemma ubl2n :
    ∀ a : Fin 7, ∀ r3 : Fin 2, ∀ r5 : Fin 4, ∀ s1 : Fin 7, ∀ s2 : Fin 3, ∀ s3 : Fin 2,
      4 ≤ a.val → 1 ≤ r5.val → 4 ≤ s1.val + s2.val + s3.val →
      r3.val + r5.val + s1.val + 2 * s2.val + 3 * s3.val ≤ a.val + 1 →
      (ubp a.val r3.val r5.val s1.val s2.val s3.val).1 <
        2 * (ubp a.val r3.val r5.val s1.val s2.val s3.val).2 := by
  decide +kernel

lemma ublt2 {a r3 r5 s1 s2 s3 : ℕ}
    (ha4 : 4 ≤ a) (ha6 : a ≤ 6) (hr3 : r3 ≤ 1) (hr5 : 1 ≤ r5)
    (hS4 : 4 ≤ s1 + s2 + s3)
    (hv2 : r3 + r5 + s1 + 2 * s2 + 3 * s3 ≤ a + 1) :
    ubnd a r3 r5 s1 s2 s3 < 2 := by
  have hnat := ubl2n ⟨a, by omega⟩ ⟨r3, by omega⟩ ⟨r5, by omega⟩
    ⟨s1, by omega⟩ ⟨s2, by omega⟩ ⟨s3, by omega⟩ ha4 hr5 hS4 hv2
  obtain ⟨hval, hpos⟩ := ubv a r3 r5 s1 s2 s3
  rw [← hval, div_lt_iff₀ (by exact_mod_cast hpos)]
  exact_mod_cast hnat

lemma lmnn (L : List ℕ) :
    0 ≤ (L.map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
  refine List.prod_nonneg ?_
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨m, _, rfl⟩
  positivity

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 hz19
  by_contra hlt7
  have hz20 : n.factorization 2 ≤ 6 := by omega
  obtain ⟨hz0, hz15⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hz4 : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hz0.ne']
    exact hz15
  have hbudg : S.card + R.card ≤ n.factorization 2 + 1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.two_adic_budget hn
  obtain ⟨q0, hq0R, hq05⟩ := hz19
  have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨q0, hq0R⟩
  have hz21 : 4 ≤ n.factorization 2 := by omega
  set a := n.factorization 2
  have hz22 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hz0.ne'⟩
  have hz1 : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    exact (Finset.mem_filter.mp hxR).2.2 (Finset.mem_filter.mp hxS).2.2
  have hz16 : 2 ∉ S ∪ R := by
    simp only [Finset.mem_union, S, R, Finset.mem_filter, not_or]
    exact ⟨fun h => h.2.1 rfl, fun h => h.2.1 rfl⟩
  have hz7 : n.primeFactors = insert 2 (S ∪ R) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, S, R, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hx2 : x = 2
      · exact Or.inl hx2
      · by_cases he1 : n.factorization x = 1
        · exact Or.inr (Or.inl ⟨hx, hx2, he1⟩)
        · exact Or.inr (Or.inr ⟨hx, hx2, he1⟩)
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hz22
      · exact hx
      · exact hx
  -- Cast unitary perfect equation to Q: prod (1 + 1/x^e) = 2
  have hz5 : ∏ x ∈ n.primeFactors, ((1 : ℚ) + 1 / (x : ℚ) ^ (n.factorization x)) = 2 := by
    have hn_fac : ∏ x ∈ n.primeFactors, x ^ n.factorization x = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hz0.ne'
    have hz17 : (0 : ℚ) < ∏ x ∈ n.primeFactors, ((x : ℚ) ^ (n.factorization x)) :=
      Finset.prod_pos fun x hx => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hx).pos) _
    have hz18 : ∏ x ∈ n.primeFactors, ((1 : ℚ) + (x : ℚ) ^ (n.factorization x)) =
        2 * ∏ x ∈ n.primeFactors, ((x : ℚ) ^ (n.factorization x)) := by
      have h1 := congrArg (Nat.cast : ℕ → ℚ) hz4
      have h2 := congrArg (Nat.cast : ℕ → ℚ) hn_fac
      push_cast at h1 h2
      rw [h1, h2]
    have hdiv : ∏ x ∈ n.primeFactors, ((1 : ℚ) + 1 / (x : ℚ) ^ (n.factorization x)) =
        (∏ x ∈ n.primeFactors, ((1 : ℚ) + (x : ℚ) ^ (n.factorization x))) /
          (∏ x ∈ n.primeFactors, ((x : ℚ) ^ (n.factorization x))) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx0 : ((x : ℚ) ^ (n.factorization x)) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hx).ne_zero)
      field_simp
      ring
    rw [hdiv, hz18, mul_div_cancel_right₀ _ hz17.ne']
  -- Partition S into S1, S2, S3
  set S1 := S.filter (fun p => p % 4 = 1)
  set S2 := S.filter (fun p => p % 8 = 3)
  set S3 := S.filter (fun p => p % 8 = 7)
  have hz2 : S = S1 ∪ (S2 ∪ S3) := by
    ext p
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter]
    constructor
    · intro hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2.1
      have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
      have hmod : p % 4 = 1 ∨ p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases hmod with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun p h1 h3 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun p h2 h3 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
  have hS_card : S.card = S1.card + S2.card + S3.card := by
    rw [hz2, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23, add_assoc]
  -- Partition R into {3}? and R5 = R.erase 3
  set R5 := R.erase 3
  set r3 : ℕ := if 3 ∈ R then 1 else 0
  have hR_card : R.card = r3 + R5.card := by
    by_cases h3R : 3 ∈ R
    · simp only [r3, if_pos h3R, R5]
      have := Finset.card_erase_add_one h3R
      omega
    · simp only [r3, if_neg h3R, R5, Finset.erase_eq_of_notMem h3R, zero_add]
  have hz8 : 1 ≤ R5.card := Finset.card_pos.mpr ⟨q0, Finset.mem_erase.mpr ⟨by omega, hq0R⟩⟩
  -- 2-adic valuation budget
  have hz13 : r3 + R5.card + S1.card + 2 * S2.card + 3 * S3.card ≤ a + 1 := by
    have hz23 : (2 * n).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (by decide) hz0.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, add_comm]
    have hz14 : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)).factorization 2 =
        ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 := by
      rw [Nat.factorization_prod (fun x _ => by positivity), Finsupp.finsetSum_apply]
    have hsub : S ∪ R ⊆ n.primeFactors := by
      rw [hz7]; exact Finset.subset_insert _ _
    have hz24 : ∑ x ∈ S ∪ R, (1 + x ^ n.factorization x).factorization 2 ≤ a + 1 := by
      calc ∑ x ∈ S ∪ R, (1 + x ^ n.factorization x).factorization 2
          ≤ ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 :=
            Finset.sum_le_sum_of_subset hsub
        _ = a + 1 := by rw [← hz14, hz4, hz23]
    rw [Finset.sum_union hz1, hz2,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.sum_union hd23] at hz24
    have hz36 : R.card ≤ ∑ x ∈ R, (1 + x ^ n.factorization x).factorization 2 := by
      calc R.card = ∑ _x ∈ R, 1 := by simp
        _ ≤ ∑ x ∈ R, (1 + x ^ n.factorization x).factorization 2 := Finset.sum_le_sum fun x hx => by
            have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
            have hx2 := (Finset.mem_filter.mp hx).2.1
            have hodd := (hxp.odd_of_ne_two hx2).pow (n := n.factorization x)
            have h2d : 2 ∣ 1 + x ^ n.factorization x := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
            exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2d
    have hz33 : S1.card ≤ ∑ x ∈ S1, (1 + x ^ n.factorization x).factorization 2 := by
      calc S1.card = ∑ _x ∈ S1, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
            have hxS := (Finset.mem_filter.mp hx).1
            have he1 := (Finset.mem_filter.mp hxS).2.2
            have hm := (Finset.mem_filter.mp hx).2
            rw [he1, pow_one]
            exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    have hz34 : 2 * S2.card ≤ ∑ x ∈ S2, (1 + x ^ n.factorization x).factorization 2 := by
      calc 2 * S2.card = ∑ _x ∈ S2, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
            have hxS := (Finset.mem_filter.mp hx).1
            have he1 := (Finset.mem_filter.mp hxS).2.2
            have hm := (Finset.mem_filter.mp hx).2
            rw [he1, pow_one]
            exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
    have hz35 : 3 * S3.card ≤ ∑ x ∈ S3, (1 + x ^ n.factorization x).factorization 2 := by
      calc 3 * S3.card = ∑ _x ∈ S3, 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
            have hxS := (Finset.mem_filter.mp hx).1
            have he1 := (Finset.mem_filter.mp hxS).2.2
            have hm := (Finset.mem_filter.mp hx).2
            rw [he1, pow_one]
            exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
    omega
  -- Now bound each factor of hz5!
  have hz11 : S1.card ≤ 6 := by omega
  have hz9 : S2.card ≤ 3 := by omega
  have hz12 : S3.card ≤ 2 := by omega
  have hR5_le7 : R5.card ≤ 7 := by omega
  have hz25 : ∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) ≤
      (([5, 13, 17, 29, 37, 41].take S1.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
    have heq : ∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) =
        ∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ)) :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2, pow_one]
    rw [heq]
    exact OMA.Helpers.bs1 (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
       (Finset.mem_filter.mp hp).2⟩) hz11
  have hz26 : ∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) ≤
      (((if r3 = 1 then [11, 19, 43] else [3, 11, 19]).take S2.card).map
        (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
    have heq : ∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) =
        ∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ)) :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2, pow_one]
    rw [heq]
    by_cases h3R : 3 ∈ R
    · have hr3 : r3 = 1 := if_pos h3R
      rw [if_pos hr3]
      apply OMA.Helpers.bs23 _ hz9
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1,
        (Finset.mem_filter.mp hp).2, fun h => Finset.disjoint_left.mp hz1 (h ▸ hpS) h3R⟩
    · have hr3 : r3 = 0 := if_neg h3R
      rw [if_neg (by omega)]
      exact OMA.Helpers.bs2 (fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
         (Finset.mem_filter.mp hp).2⟩) hz9
  have hz27 : ∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) ≤
      (([7, 23].take S3.card).map (fun m : ℕ => (1 : ℚ) + 1 / (m : ℚ))).prod := by
    have heq : ∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) =
        ∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ)) :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2, pow_one]
    rw [heq]
    exact OMA.Helpers.bs3 (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
       (Finset.mem_filter.mp hp).2⟩) hz12
  have hz28 : ∏ q ∈ R5, ((1 : ℚ) + 1 / (q : ℚ) ^ (n.factorization q)) ≤
      (26 / 25 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1) := by
    apply OMA.Helpers.br5 _ hz8
    intro q hq
    have hqR := Finset.mem_of_mem_erase hq
    have hq3 := (Finset.mem_erase.mp hq).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
    have hq2 := (Finset.mem_filter.mp hqR).2.1
    have hqe1 := (Finset.mem_filter.mp hqR).2.2
    have hqe0 : 0 < n.factorization q :=
      hqp.factorization_pos_of_dvd hz0.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hqR).1)
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      have : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
      omega
    exact ⟨hqp, hq5, by omega⟩
  have hz29 : ∏ q ∈ R, ((1 : ℚ) + 1 / (q : ℚ) ^ (n.factorization q)) ≤
      ((10 / 9 : ℚ) ^ r3) * ((26 / 25 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1)) := by
    by_cases h3R : 3 ∈ R
    · have hr3 : r3 = 1 := if_pos h3R
      rw [hr3, pow_one, ← Finset.mul_prod_erase R _ h3R]
      have h3e : 2 ≤ n.factorization 3 := by
        have h1 := (Finset.mem_filter.mp h3R).2.2
        have h0 := Nat.prime_three.factorization_pos_of_dvd hz0.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h3R).1)
        omega
      have hz40 : ((1 : ℚ) + 1 / ((3 : ℕ) : ℚ) ^ (n.factorization 3)) ≤ 10 / 9 := by
        have hpow : (9 : ℚ) ≤ ((3 : ℕ) : ℚ) ^ (n.factorization 3) := by
          have : 3 ^ 2 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) h3e
          exact_mod_cast this
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) hpow]
      exact mul_le_mul hz40 hz28 (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
    · have hr3 : r3 = 0 := if_neg h3R
      rw [hr3, pow_zero, one_mul]
      simpa [R5, Finset.erase_eq_of_notMem h3R] using hz28
  -- Combine all factors!
  have hz6 : (2 : ℚ) =
      ((1 : ℚ) + 1 / (2 : ℚ) ^ a) *
      (∏ q ∈ R, ((1 : ℚ) + 1 / (q : ℚ) ^ (n.factorization q))) *
      (∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p))) *
      (∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p))) *
      (∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p))) := by
    have hz41 : ∏ x ∈ n.primeFactors, ((1 : ℚ) + 1 / (x : ℚ) ^ (n.factorization x)) =
        ((1 : ℚ) + 1 / (2 : ℚ) ^ a) *
        (∏ q ∈ R, ((1 : ℚ) + 1 / (q : ℚ) ^ (n.factorization q))) *
        (∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p))) *
        (∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p))) *
        (∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p))) := by
      rw [hz7, Finset.prod_insert hz16, Finset.prod_union hz1, hz2,
        Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        Finset.prod_union hd23]
      change ((1 : ℚ) + 1 / ((2 : ℕ) : ℚ) ^ a) * _ = _
      norm_num
      ring
    exact hz5.symm.trans hz41
  have hz30 : (2 : ℚ) ≤ OMA.Helpers.ubnd a r3 R5.card S1.card S2.card S3.card := by
    rw [hz6]
    unfold OMA.Helpers.ubnd
    have hnn_2 : 0 ≤ (1 : ℚ) + 1 / (2 : ℚ) ^ a := by positivity
    have hnn_1 : 0 ≤ ∏ p ∈ S1, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hz37 : 0 ≤ ∏ p ∈ S2, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hz38 : 0 ≤ ∏ p ∈ S3, ((1 : ℚ) + 1 / (p : ℚ) ^ (n.factorization p)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hz3 : 0 ≤ ((1 : ℚ) + 1 / (2 : ℚ) ^ a) *
        (((10 / 9 : ℚ) ^ r3) * ((26 / 25 : ℚ) * (50 / 49 : ℚ) ^ (R5.card - 1))) := by positivity
    have hz10 := OMA.Helpers.lmnn ([5, 13, 17, 29, 37, 41].take S1.card)
    have hz39 := OMA.Helpers.lmnn
      ((if r3 = 1 then [11, 19, 43] else [3, 11, 19]).take S2.card)
    have h1 := mul_le_mul_of_nonneg_left hz29 hnn_2
    have h2 := mul_le_mul h1 hz25 hnn_1 hz3
    have h3 := mul_le_mul h2 hz26 hz37 (mul_nonneg hz3 hz10)
    have h4 := mul_le_mul h3 hz27 hz38 (mul_nonneg (mul_nonneg hz3 hz10) hz39)
    linarith [h4]
  have hz32 : r3 ≤ 1 := by dsimp [r3]; split_ifs <;> omega
  have hz31 := OMA.Helpers.ublt2
    hz21 hz20 hz32 hz8 (by omega) hz13
  linarith
