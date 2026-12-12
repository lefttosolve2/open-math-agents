import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H3.R1.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H3.R1.H4.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1_H1_R1

/- For q in the support, draw p → q if q divides 1+p^e(p).
By the unitary product formula (the root reduction by @adammcarter)
this directed graph is strongly connected. In fact the argument works
for any finite set of primes satisfying the balance equation. If A were
a nonempty proper closed set, its successor product would divide twice
its block product, but would lie strictly between the two multiples.
Applying this cut argument to the fixed point of a local exploration
separates a bound on out-degree from a bound on the number of rounds. -/

open Finset

/-- Every nonempty subset of the support closed under taking prime
divisors of the block successors is the entire support. -/
lemma no_closed_cut (P A : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (bal : (∏ p ∈ P, (1+p^e p)) = 2 * ∏ p ∈ P, p^e p)
    (sub : A ⊆ P) (hne : A.Nonempty)
    (closed : ∀ p ∈ A, ∀ q ∈ P, q ∣ 1+p^e p → q ∈ A) : P ⊆ A := by
  by_contra bad
  let B := P \ A
  have hB : B.Nonempty := sdiff_nonempty.mpr bad
  have hBP : B ⊆ P := sdiff_subset
  let U := fun T : Finset ℕ => ∏ p ∈ T, p^e p
  let V := fun T : Finset ℕ => ∏ p ∈ T, (1+p^e p)
  have pos (T : Finset ℕ) (hs : T ⊆ P) : 0 < U T :=
    prod_pos fun p h => pow_pos (hp p (hs h)).pos _
  have inc (T : Finset ℕ) (hs : T ⊆ P) (ht : T.Nonempty) : U T < V T :=
    prod_lt_prod_of_nonempty (fun p h => pow_pos (hp p (hs h)).pos _)
      (fun p _ => Nat.lt_add_of_pos_left (by decide)) ht
  have split : V A * V B = 2 * U A * U B := by
    rw [mul_comm (V A), mul_assoc 2, mul_comm (U A)]
    unfold V U B
    rw [prod_sdiff sub, prod_sdiff sub]
    exact bal
  have cop : (V A).Coprime (U B) := by
    refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right _ ?_
    have hqP := hBP hq
    apply Nat.Coprime.symm
    apply (hp q hqP).coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨p,hpA,hdiv⟩ := ((hp q hqP).prime.dvd_finsetProd_iff
      (fun p => 1+p^e p)).mp hd
    exact (mem_sdiff.mp hq).2 (closed p hpA q hqP hdiv)
  have dv : V A ∣ 2 * U A :=
    cop.dvd_of_dvd_mul_right (split ▸ dvd_mul_right _ (V B))
  obtain ⟨k,hk⟩ := dv
  have hlt := inc A sub hne
  have ha := pos A sub
  have hk2 : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (V A) h
    omega
  have hk1 : k = 1 := by
    by_contra h
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  rw [hk1,mul_one] at hk
  rw [hk] at split
  exact (inc B hBP hB).ne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < V A) split).symm

lemma ball_bound (P : Finset ℕ) (e : ℕ → ℕ) (r b d : ℕ)
    (hr : r ∈ P) (hp : ∀ p ∈ P, p.Prime)
    (bal : (∏ p ∈ P, (1+p^e p)) = 2 * ∏ p ∈ P, p^e p)
    (degree : ∀ p ∈ P, (P.filter fun q => q ∣ 1+p^e p).card ≤ b)
    (stop : let F := fun T : Finset ℕ => T ∪ T.biUnion
                (fun p => P.filter fun q => q ∣ 1+p^e p)
            F^[d+1] {r} ⊆ F^[d] {r}) : P.card ≤ (1+b)^d := by
  let N := fun p => P.filter fun q => q ∣ 1+p^e p
  let F := fun T : Finset ℕ => T ∪ T.biUnion N
  have step (i : ℕ) : r ∈ F^[i] {r} ∧ F^[i] {r} ⊆ P ∧ (F^[i] {r}).card ≤ (1+b)^i := by
    induction i with
    | zero => simp [hr]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hm,hs,hc⟩ := ih
      refine ⟨mem_union_left _ hm, ?_, ?_⟩
      · intro q h
        rcases mem_union.mp h with hq | hq
        · exact hs hq
        obtain ⟨p,_,hqp⟩ := mem_biUnion.mp hq
        exact (mem_filter.mp hqp).1
      · let A := F^[i] {r}
        calc
          (F A).card ≤ A.card + (A.biUnion N).card := card_union_le _ _
          _ ≤ A.card + A.card * b :=
            Nat.add_le_add_left (card_biUnion_le_card_mul A N b
              (fun p h => degree p (hs h))) _
          _ = A.card * (1+b) := by ring
          _ ≤ (1+b)^(i+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hc
  obtain ⟨hm,hs,hc⟩ := step d
  refine (card_le_card (no_closed_cut P _ e hp bal hs ⟨r,hm⟩ ?_)).trans hc
  intro p h q hq hd
  change F^[d+1] {r} ⊆ F^[d] {r} at stop
  rw [Function.iterate_succ_apply'] at stop
  exact stop (mem_union_right _ (mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨hq,hd⟩⟩))

/-- Start from any prime of the support. All vertices are reachable. -/
lemma connected (P : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (bal : (∏ p ∈ P, (1+p^e p)) = 2 * ∏ p ∈ P, p^e p)
    {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P) :
    Relation.ReflTransGen (fun p q => p ∈ P ∧ q ∈ P ∧ q ∣ 1+p^e p) r s := by
  classical
  let E := fun p q => p ∈ P ∧ q ∈ P ∧ q ∣ 1+p^e p
  let A := P.filter (Relation.ReflTransGen E r)
  have hne : A.Nonempty := ⟨r,mem_filter.mpr ⟨hr,.refl⟩⟩
  have closed : ∀ p ∈ A, ∀ q ∈ P, q ∣ 1+p^e p → q ∈ A := by
    intro p h q hq hd
    obtain ⟨hpP,hpR⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,hpR.tail ⟨hpP,hq,hd⟩⟩
  exact (mem_filter.mp (no_closed_cut P A e hp bal (filter_subset _ _) hne closed hs)).2

/-- Conversely the discovery process on any finite support stabilizes
by the support size, even without the balance identity. -/
lemma stable (P : Finset ℕ) (e : ℕ → ℕ) (r k : ℕ) (hr : r ∈ P) (hk : P.card ≤ k) :
    let F := fun T : Finset ℕ => T ∪ T.biUnion
                (fun p => P.filter fun q => q ∣ 1+p^e p)
    F^[k+1] {r} ⊆ F^[k] {r} := by
  let F := fun T : Finset ℕ => T ∪ T.biUnion
                (fun p => P.filter fun q => q ∣ 1+p^e p)
  have aux (i : ℕ) : F^[i] {r} ⊆ P ∧
      (F^[i+1] {r} = F^[i] {r} ∨ i+1 ≤ (F^[i] {r}).card) := by
    induction i with
    | zero => exact ⟨by simpa using hr, Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨hs,hu⟩ := ih
      constructor
      · rw [Function.iterate_succ_apply']
        intro q h
        rcases mem_union.mp h with hq | hq
        · exact hs hq
        obtain ⟨p,_,hqp⟩ := mem_biUnion.mp hq
        exact (mem_filter.mp hqp).1
      · rcases hu with he | ht
        · left
          rw [Function.iterate_succ_apply' F (i+1),he,← Function.iterate_succ_apply' F i {r},he]
        · by_cases he : F^[i+1] {r} = F^[i] {r}
          · left
            rw [Function.iterate_succ_apply' F (i+1),he,← Function.iterate_succ_apply' F i {r},he]
          right
          have sub : F^[i] {r} ⊆ F^[i+1] {r} := by
            rw [Function.iterate_succ_apply' F i]
            exact subset_union_left
          have hc := card_lt_card (show F^[i] {r} ⊂ F^[i+1] {r} from
            ⟨sub,fun h => he (Subset.antisymm h sub)⟩)
          omega
  obtain ⟨hs,he|ht⟩ := aux k
  · exact he.subset
  · have := card_le_card hs
    omega

open OMA.R_Erdos1052_erdos_1052_R1

/-- A uniform bound on the number of distinct targets at a single source. -/
def H1 : Prop := ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n % 8 = 0 →
    ∀ p ∈ n.primeFactors,
      (n.primeFactors.filter fun q => q ∣ 1+p^n.factorization p).card ≤ b

/-- The process starting from 3 stops acquiring new targets by round d. -/
def H2 : Prop := ∃ d : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n % 8 = 0 →
    let F := fun T : Finset ℕ => T ∪ T.biUnion
      (fun p => n.primeFactors.filter fun q => q ∣ 1+p^n.factorization p)
    F^[d+1] {3} ⊆ F^[d] {3}

lemma start {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 2) :
    3 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨by decide,?_,hn.2.ne'⟩
  by_contra h
  have := Nat.factorization_eq_zero_of_not_dvd h
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1.H1 := by
  rintro ⟨b,hb⟩ ⟨d,hd⟩
  refine ⟨(1+b)^d,?_⟩
  intro n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm
  apply ball_bound n.primeFactors n.factorization 3 b d (start hn h3)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) _ (hb n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm) (hd n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm)
  rw [prod_eq_two_mul hn,prod_primeFactors_pow_self hn.2.ne']

theorem necessary (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1.H1) : H1 ∧ H2 := by
  obtain ⟨k,hk⟩ := h
  constructor
  · refine ⟨k,?_⟩
    intro n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm p _
    exact (card_filter_le _ _).trans (hk n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm)
  · refine ⟨k,?_⟩
    intro n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm
    exact stable n.primeFactors n.factorization 3 k (start hn h3) (hk n hn S hs hc h3 h5 h8 h27 h9 hL h7 hm)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1_H1_R1
