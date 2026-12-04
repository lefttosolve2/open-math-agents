import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2

theorem L1 : ∀ (p : ℕ) (hp : p.Prime), 1 ≤ (p - 1).centralBinom.factorization p := by
  intro p hp
  let n := p - 1
  change 0 < n.centralBinom.factorization p
  have hp2 := hp.two_le
  have hnlt : n < p := by dsimp [n]; omega
  have hple : p ≤ 2 * n := by dsimp [n]; omega
  have hs : 2 * n - n = n := by omega
  have hid : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h : (2 * n).choose n * n.factorial * (2 * n - n).factorial =
        (2 * n).factorial := by
      apply Nat.choose_mul_factorial_mul_factorial <;> omega
    rw [hs] at h
    simpa only [Nat.centralBinom, two_mul] using h
  have hbig : p ∣ (2 * n).factorial := by
    rwa [hp.dvd_factorial]
  have hsmall : ¬ p ∣ n.factorial := by
    rw [hp.dvd_factorial]
    omega
  rw [← hid] at hbig
  have hd : p ∣ n.centralBinom :=
    (hp.dvd_mul.mp ((hp.dvd_mul.mp hbig).resolve_right hsmall)).resolve_right hsmall
  have hne : n.centralBinom ≠ 0 := by
    intro hz
    apply Nat.factorial_ne_zero (2 * n)
    simpa [hz] using hid.symm
  apply hp.factorization_pos_of_dvd <;> assumption

theorem L2 : ∀ (p : ℕ) (hp : p.Prime) (t : ℕ), t ≤ (p ^ t - 1).centralBinom.factorization p := by
  intro p hp t
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
      have hp2 := hp.two_le
      have ht : 1 ≤ p ^ t := Nat.succ_le_of_lt (pow_pos hp.pos t)
      have hr : p - 1 < p ^ (1 : ℕ) := by
        rw [pow_one]
        omega
      have hdecomp : p ^ (t + 1) - 1 = p ^ (1 : ℕ) * (p ^ t - 1) + (p - 1) := by
        have hm := congrArg (fun x : ℕ => p * x) (Nat.sub_add_cancel ht)
        rw [Nat.mul_add, Nat.mul_one] at hm
        rw [pow_succ', pow_one]
        omega
      have hbase := L1 p hp
      change t + 1 ≤ (p ^ (t + 1) - 1).centralBinom.factorization p
      rw [hdecomp]
      rw [OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.central_chunk] <;>
        first
        | assumption
        | omega
        | split <;> omega

theorem L3_aux1 (p : ℕ) (hp : p.Prime) (t a b : ℕ) (hb : b < p ^ t) :
    a.centralBinom.factorization p ≤ (p ^ t * a + b).centralBinom.factorization p ∧
    b.centralBinom.factorization p ≤ (p ^ t * a + b).centralBinom.factorization p := by
  have C := @OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.central_chunk
  first
  | apply C <;> assumption
  | rw [and_comm]
    apply C <;> assumption
  | have h :
        a.centralBinom.factorization p + b.centralBinom.factorization p ≤
          (p ^ t * a + b).centralBinom.factorization p := by
      first
      | apply C <;> assumption
      | rw [Nat.add_comm (a.centralBinom.factorization p)]
        apply C <;> assumption
    constructor <;> omega
  | grind only [OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.central_chunk]

theorem L3 : ∀ (p : ℕ) (hp : p.Prime) (t q : ℕ),
    ((Finset.range ((p ^ t) ^ q)).filter
      (fun r => r.centralBinom.factorization p < t)).card ≤ (p ^ t - 1) ^ q := by
  intro p hp t q
  let D := p ^ t
  have hD : 0 < D := pow_pos hp.pos _
  let S (k : ℕ) := (Finset.range (D ^ k)).filter
    (fun r => r.centralBinom.factorization p < t)
  have memS (k r : ℕ) :
      r ∈ S k ↔ r < D ^ k ∧ r.centralBinom.factorization p < t := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
  change (S q).card ≤ (D - 1) ^ q
  induction q with
  | zero =>
      simpa only [S, pow_zero, Finset.card_range] using
        (Finset.card_le_card (Finset.filter_subset
          (fun r : ℕ => r.centralBinom.factorization p < t) (Finset.range 1)))
  | succ q ih =>
      calc
        (S (q + 1)).card ≤ ((S q).product (Finset.range (D - 1))).card := by
          refine Finset.card_le_card_of_injOn (fun r : ℕ => (r / D, r % D)) ?_ ?_
          · intro r hr
            obtain ⟨hrange, hval⟩ := (memS (q + 1) r).mp hr
            have hquot : r / D < D ^ q := (Nat.div_lt_iff_lt_mul hD).2 (by
              simpa only [pow_succ] using hrange)
            have hmod : r % D < D := Nat.mod_lt r hD
            have hc :
                (r / D).centralBinom.factorization p ≤
                    (D * (r / D) + r % D).centralBinom.factorization p ∧
                (r % D).centralBinom.factorization p ≤
                    (D * (r / D) + r % D).centralBinom.factorization p :=
              L3_aux1 p hp t (r / D) (r % D) hmod
            rw [Nat.div_add_mod] at hc
            have hres : r % D < D - 1 := by
              have htop : t ≤ (D - 1).centralBinom.factorization p := L2 p hp t
              have hne : r % D ≠ D - 1 := by
                intro he
                have hv := hc.2.trans_lt hval
                rw [he] at hv
                exact (not_lt_of_ge htop) hv
              omega
            exact Finset.mem_product.mpr
              ⟨(memS q (r / D)).mpr ⟨hquot, hc.1.trans_lt hval⟩,
                Finset.mem_range.mpr hres⟩
          · intro a ha b hb hab
            have hq : a / D = b / D := congrArg Prod.fst hab
            have hr : a % D = b % D := congrArg Prod.snd hab
            calc
              a = D * (a / D) + a % D := (Nat.div_add_mod a D).symm
              _ = D * (b / D) + b % D := by rw [hq, hr]
              _ = b := Nat.div_add_mod b D
        _ = (S q).card * (D - 1) := by
          have hprod :
              ((S q).product (Finset.range (D - 1))).card =
                (S q).card * (Finset.range (D - 1)).card := by
            first
            | exact Finset.card_product (S q) (Finset.range (D - 1))
            | exact Finset.card_product
          rw [Finset.card_range] at hprod
          exact hprod
        _ ≤ (D - 1) ^ q * (D - 1) := Nat.mul_le_mul_right _ ih
        _ = (D - 1) ^ (q + 1) := (pow_succ _ _).symm

theorem L4 : ∀ (d q : ℕ), (d + 1 + q) * d ^ q ≤ (d + 1) * (d + 1) ^ q := by
  intro d q
  induction q with
  | zero => simp
  | succ q ih =>
      have hstep : (d + 1 + (q + 1)) * d ≤ (d + 1 + q) * (d + 1) := by
        calc
          (d + 1 + (q + 1)) * d
              ≤ (d + 1 + (q + 1)) * d + (q + 1) := by omega
          _ = (d + 1 + q) * (d + 1) := by ring
      calc
        (d + 1 + (q + 1)) * d ^ (q + 1)
            = ((d + 1 + (q + 1)) * d) * d ^ q := by rw [pow_succ] <;> ring
        _ ≤ ((d + 1 + q) * (d + 1)) * d ^ q :=
          Nat.mul_le_mul_right (d ^ q) hstep
        _ = ((d + 1 + q) * d ^ q) * (d + 1) := by ring
        _ ≤ ((d + 1) * (d + 1) ^ q) * (d + 1) :=
          Nat.mul_le_mul_right (d + 1) ih
        _ = (d + 1) * (d + 1) ^ (q + 1) := by rw [pow_succ] <;> ring

theorem L5 : ∀ (p : ℕ) (hp : p.Prime) (t a : ℕ), ∃ b : ℕ, a * ((Finset.range (p ^ b)).filter (fun r => r.centralBinom.factorization p < t)).card ≤ p ^ b := by
  intro p hp t a
  let D : ℕ := p ^ t
  let q : ℕ := a * D
  have hD : 0 < D := pow_pos hp.pos _
  have hd : D - 1 + 1 = D := by omega
  have h4 : (D + q) * (D - 1) ^ q ≤ D * D ^ q := by
    simpa only [hd] using (L4 (D - 1) q)
  have hq : q ≤ D + q := by omega
  have hm : D * (a * (D - 1) ^ q) ≤ D * D ^ q := calc
    D * (a * (D - 1) ^ q) = q * (D - 1) ^ q := by
      change D * (a * (D - 1) ^ q) = (a * D) * (D - 1) ^ q
      rw [← Nat.mul_assoc, Nat.mul_comm D a]
    _ ≤ (D + q) * (D - 1) ^ q := Nat.mul_le_mul_right _ hq
    _ ≤ D * D ^ q := h4
  have hc : a * (D - 1) ^ q ≤ D ^ q := by
    by_contra hn
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hD)
  refine ⟨t * q, ?_⟩
  rw [pow_mul]
  exact (Nat.mul_le_mul_left a (L3 p hp t q)).trans hc

theorem L6 : ∀ (A N : ℕ) (S T : Finset ℕ), ((Finset.range N).filter (fun r => r / A ∈ T ∧ r % A ∈ S)).card ≤ T.card * S.card := by
  intro A N S T
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun r : ℕ => (r / A, r % A)) ?_ ?_
  · intro r hr
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hr).2
  · intro x hx y hy h
    have hdiv : x / A = y / A := congrArg Prod.fst h
    have hmod : x % A = y % A := congrArg Prod.snd h
    calc
      x = A * (x / A) + x % A := (Nat.div_add_mod x A).symm
      _ = A * (y / A) + y % A := by rw [hdiv, hmod]
      _ = y := Nat.div_add_mod y A

theorem L7 : ∀ (A B : ℕ) (hA : 0 < A) (S T : Finset ℕ), ((Finset.range (A * B)).filter (fun r => r / A ∈ T ∨ r % A ∈ S)).card ≤ B * S.card + T.card * A := by
  intro A B hA S T
  let U := (Finset.range (A * B)).filter (fun r => r / A ∈ Finset.range B ∧ r % A ∈ S)
  let V := (Finset.range (A * B)).filter (fun r => r / A ∈ T ∧ r % A ∈ Finset.range A)
  have hsub :
      (Finset.range (A * B)).filter (fun r => r / A ∈ T ∨ r % A ∈ S) ⊆ U ∪ V := by
    intro r hr
    obtain ⟨hrange, hT | hS⟩ := Finset.mem_filter.mp hr
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hrange, hT, Finset.mem_range.mpr (Nat.mod_lt r hA)⟩))
    · have hquot : r / A < B := (Nat.div_lt_iff_lt_mul hA).mpr (by
        rw [Nat.mul_comm B A]
        exact Finset.mem_range.mp hrange)
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hrange, Finset.mem_range.mpr hquot, hS⟩))
  have hU : U.card ≤ B * S.card := by
    simpa only [U, Finset.card_range] using (L6 A (A * B) S (Finset.range B))
  have hV : V.card ≤ T.card * A := by
    simpa only [V, Finset.card_range] using (L6 A (A * B) (Finset.range A) T)
  calc
    _ ≤ (U ∪ V).card := Finset.card_le_card hsub
    _ ≤ U.card + V.card := by apply Finset.card_union_le
    _ ≤ B * S.card + T.card * A := Nat.add_le_add hU hV

theorem L8 : ∀ (p : ℕ) (hp : p.Prime) (m : ℕ), m + 1 ≤ p ^ m := by
  intro p hp m
  induction m with
  | zero => simp
  | succ m ih =>
      have hpos : 0 < p ^ m := pow_pos hp.pos _
      have hmul : 2 * p ^ m ≤ p ^ m * p := by
        simpa only [Nat.mul_comm (p ^ m) 2] using
          (Nat.mul_le_mul_left (p ^ m) hp.two_le)
      rw [pow_succ]
      omega

theorem L9 : ∀ (p : ℕ) (hp : p.Prime) (L m r : ℕ)
    (hl : L ≤ r % (p ^ m))
    (hq : (Finset.range (p ^ m)).sum
      (fun s => (s.descFactorial L).factorization p) + 1 ≤
        (r / (p ^ m)).centralBinom.factorization p),
    ¬ (r < L ∨
      r.centralBinom.factorization p < (r.descFactorial L).factorization p) := by
  intro p hp L m r hl hq
  have hpos : 0 < p ^ m := pow_pos hp.pos _
  have hrem : r % (p ^ m) < p ^ m := Nat.mod_lt r hpos
  have hsum :
      ((r % (p ^ m)).descFactorial L).factorization p ≤
        (Finset.range (p ^ m)).sum
          (fun s => (s.descFactorial L).factorization p) :=
    Finset.single_le_sum (f := fun s => (s.descFactorial L).factorization p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hrem)
  have hsplit : p ^ m * (r / (p ^ m)) + r % (p ^ m) = r :=
    Nat.div_add_mod r (p ^ m)
  have hlen : L ≤ r := le_trans hl (Nat.mod_le r (p ^ m))
  have hfall :=
    @OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.stable_block
      p L (r % (p ^ m)) m hp hl hrem (r / (p ^ m))
  have hcentral :
      (r / (p ^ m)).centralBinom.factorization p ≤
        (p ^ m * (r / (p ^ m)) + r % (p ^ m)).centralBinom.factorization p := by
    rw [@OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.central_chunk
      p hp m (r / (p ^ m)) (r % (p ^ m)) hrem]
    omega
  rw [hsplit] at hfall hcentral
  intro h
  rcases h with h | h
  · exact (not_lt_of_ge hlen) h
  · omega

theorem L10 : ∀ (p : ℕ) (hp : p.Prime) (L c : ℕ) (hL : 0 < L) (hc : 0 < c), ∃ h : ℕ, L ≤ p ^ h ∧ c * ((Finset.range (p ^ h)).filter (fun r => r < L ∨ r.centralBinom.factorization p < (r.descFactorial L).factorization p)).card ≤ p ^ h := by
  classical
  intro p hp L c hL hc
  let m := 2 * c * L
  let A := p ^ m
  have hA : 0 < A := pow_pos hp.pos _
  have hmA : 2 * c * L ≤ A := (Nat.le_succ m).trans (L8 p hp m)
  have hLA : L ≤ A := by
    have hc' : 1 ≤ 2 * c := by omega
    exact (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L hc' :
      L ≤ 2 * c * L).trans hmA
  let t := (Finset.range A).sum (fun s => (s.descFactorial L).factorization p) + 1
  obtain ⟨b, hb⟩ := L5 p hp t (2 * c)
  let B := p ^ b
  let T := (Finset.range B).filter (fun r => r.centralBinom.factorization p < t)
  have hB : 0 < B := pow_pos hp.pos _
  have hT : 2 * c * T.card ≤ B := hb
  let U := (Finset.range (A * B)).filter (fun r =>
    r < L ∨ r.centralBinom.factorization p < (r.descFactorial L).factorization p)
  have hsub : U ⊆ (Finset.range (A * B)).filter
      (fun r => r / A ∈ T ∨ r % A ∈ Finset.range L) := by
    intro r hr
    obtain ⟨hrange, hbad⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hrange, ?_⟩
    by_cases hq : r / A ∈ T
    · exact Or.inl hq
    by_cases hs : r % A ∈ Finset.range L
    · exact Or.inr hs
    exfalso
    have hqB : r / A < B := by
      rw [Nat.div_lt_iff_lt_mul hA]
      have hrlt : r < A * B := Finset.mem_range.mp hrange
      simpa only [Nat.mul_comm A B] using hrlt
    have hrem : L ≤ r % A := by
      apply le_of_not_gt
      intro hlt
      exact hs (Finset.mem_range.mpr hlt)
    have hval : t ≤ (r / A).centralBinom.factorization p := by
      apply le_of_not_gt
      intro hlt
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqB, hlt⟩)
    exact (L9 p hp L m r hrem hval) hbad
  have hcard : U.card ≤ B * L + T.card * A :=
    (Finset.card_le_card hsub).trans (by
      simpa only [Finset.card_range] using L7 A B hA (Finset.range L) T)
  refine ⟨m + b, ?_⟩
  simp only [pow_add]
  change L ≤ A * B ∧ c * U.card ≤ A * B
  constructor
  · have hAB : A ≤ A * B := by
      have hB' : 1 ≤ B := by omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left A hB'
    exact hLA.trans hAB
  · have hdbl : 2 * (c * U.card) ≤ 2 * (A * B) := calc
      2 * (c * U.card) = (2 * c) * U.card := by ring
      _ ≤ (2 * c) * (B * L + T.card * A) :=
        Nat.mul_le_mul_left _ hcard
      _ = B * (2 * c * L) + (2 * c * T.card) * A := by ring
      _ ≤ B * A + B * A :=
        Nat.add_le_add (Nat.mul_le_mul_left B hmA) (Nat.mul_le_mul_right A hT)
      _ = 2 * (A * B) := by ring
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.H2 := by
  exact L10
