import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3
import Mathlib

/-!
# Supplier-forest boundary reduction (`Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H1.R2`)

Let `V = U.filter L` be the set of simple odd prime divisors of `2^a + 1` that have a strictly
larger linear supplier `r ∈ n.primeFactors.erase 2` (`p < r`, `p ∣ 1 + r`, `p ∣ 1 + r ^ v_r(n)`).
Following the supplier-forest layer-decay argument of `@thematthewdunlop-cpu` (desk note `#357055`),
we attach each `p ∈ V` that has a strictly larger linear supplier inside `V` to one such parent,
forming a finite forest whose roots are the boundary targets
`Roots = V.filter (fun p => ∀ r ∈ V, p < r → ¬ p ∣ 1 + r)`.

By induction on layers `G j = ∏_{depth p = j} p`, the children of each odd prime `r` are distinct
odd primes dividing `(r + 1) / 2`, so `2 * G (j + 1) ≤ G j + 1`, giving `2^j * (G j - 1) ≤ T - 1`
where `T = G 0 = ∏ p ∈ Roots, p`. Thus `depth p < T` for every `p ∈ V` and `∏ p ∈ V, p ≤ T ^ T`.

Every boundary target `p ∈ Roots` must be linearly supplied by some `r ∈ (n.primeFactors.erase 2) \ V`
with `p ∣ 1 + r` and `p ∣ 1 + r ^ v_r(n)`, which forces `Odd (n.factorization r)`. Splitting `Roots`
according to whether `n.factorization r = 1` (`r ∈ S`, hypothesis `H1`) or `3 ≤ n.factorization r`
(hypothesis `H2`) yields `T ≤ B₁ * B₂` and hence `∏ p ∈ V, p ≤ (max 1 (B₁ * B₂)) ^ (max 1 (B₁ * B₂))`.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H1
-- Credit: @ACabrejas (formalizing the supplier-forest layer-decay argument of @thematthewdunlop-cpu, note #357055)

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R2

private lemma odd_of_dvd_one_add_pow {p r e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h1 : p ∣ 1 + r) (he : p ∣ 1 + r ^ e) : Odd e := by
  by_contra hnot
  have hev : Even e := Nat.not_odd_iff_even.mp hnot
  have : Fact p.Prime := ⟨hp⟩
  have hr : (r : ZMod p) = -1 := by
    have h0 : ((1 + r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    push_cast at h0
    linear_combination h0
  have hre : (1 : ZMod p) + (r : ZMod p) ^ e = 0 := by
    have h0 : ((1 + r ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr he
    push_cast at h0
    exact h0
  rw [hr, hev.neg_one_pow] at hre
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination hre
  have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h2z
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd)

private lemma odd_fold_finset (F : Finset ℕ) (hodd : ∀ r ∈ F, Odd r) :
    2 * (∏ r ∈ F, ((r + 1) / 2)) ≤ (∏ r ∈ F, r) + 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert r F hrF ih =>
    rw [Finset.prod_insert hrF, Finset.prod_insert hrF]
    have hodd_r : Odd r := hodd r (Finset.mem_insert_self r F)
    have hodd_F : ∀ x ∈ F, Odd x := fun x hx => hodd x (Finset.mem_insert_of_mem hx)
    have ih' := ih hodd_F
    obtain ⟨a, ha⟩ := hodd_r
    have hhalf : (r + 1) / 2 = a + 1 := by omega
    rw [hhalf, ha]
    set C := ∏ x ∈ F, ((x + 1) / 2)
    set P := ∏ x ∈ F, x
    have hsmall : C ≤ P := by omega
    have h1 : 2 * a * C ≤ 2 * a * P := Nat.mul_le_mul_left (2 * a) hsmall
    nlinarith

private lemma layer_decay (G : ℕ → ℕ) (hstep : ∀ j, 2 * G (j + 1) ≤ G j + 1) :
    ∀ j, 2 ^ j * (G j - 1) ≤ G 0 - 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : 2 * (G (j + 1) - 1) ≤ G j - 1 := by
      have h := hstep j
      omega
    calc
      2 ^ (j + 1) * (G (j + 1) - 1) = 2 ^ j * (2 * (G (j + 1) - 1)) := by ring
      _ ≤ 2 ^ j * (G j - 1) := Nat.mul_le_mul_left _ hs
      _ ≤ G 0 - 1 := ih

private lemma prod_primes_dvd_of_dvd {C : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ C, p.Prime) (hdvd : ∀ p ∈ C, p ∣ m) :
    (∏ p ∈ C, p) ∣ m := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert p C hpC ih =>
    rw [Finset.prod_insert hpC]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p C)
    have hpd : p ∣ m := hdvd p (Finset.mem_insert_self p C)
    have hCd : (∏ q ∈ C, q) ∣ m :=
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ C, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes hp hqp).mpr (fun heq => hpC (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hCd

private noncomputable def forestDepth (V : Finset ℕ) (p : ℕ) : ℕ :=
  open scoped Classical in
  if h : p ∈ V ∧ ∃ r ∈ V, p < r ∧ p ∣ 1 + r then
    forestDepth V (Classical.choose h.2) + 1
  else 0
termination_by V.sup id - p
decreasing_by
  obtain ⟨hrV, hlt, _⟩ := Classical.choose_spec h.2
  have hle : Classical.choose h.2 ≤ V.sup id := Finset.le_sup (f := id) hrV
  omega

private lemma forest_prod_le {V : Finset ℕ} (hodd : ∀ p ∈ V, p.Prime ∧ p ≠ 2) :
    let Roots := V.filter (fun p => ∀ r ∈ V, p < r → ¬ p ∣ 1 + r)
    let T := ∏ p ∈ Roots, p
    ∏ p ∈ V, p ≤ T ^ T := by
  classical
  intro Roots T
  let parent : ℕ → ℕ := fun p =>
    if h : p ∈ V ∧ ∃ r ∈ V, p < r ∧ p ∣ 1 + r then Classical.choose h.2 else p
  let layer : ℕ → Finset ℕ := fun j => V.filter (fun p => forestDepth V p = j)
  let G : ℕ → ℕ := fun j => ∏ p ∈ layer j, p
  have hlayer0 : layer 0 = Roots := by
    ext p
    simp only [layer, Roots, Finset.mem_filter]
    constructor
    · rintro ⟨hpV, hdep⟩
      refine ⟨hpV, fun r hrV hlt hdvd => ?_⟩
      have h : p ∈ V ∧ ∃ r ∈ V, p < r ∧ p ∣ 1 + r := ⟨hpV, r, hrV, hlt, hdvd⟩
      rw [forestDepth, dif_pos h] at hdep
      exact Nat.succ_ne_zero _ hdep
    · rintro ⟨hpV, hno⟩
      refine ⟨hpV, ?_⟩
      have hnot : ¬ (p ∈ V ∧ ∃ r ∈ V, p < r ∧ p ∣ 1 + r) := by
        rintro ⟨_, r, hrV, hlt, hdvd⟩
        exact hno r hrV hlt hdvd
      rw [forestDepth, dif_neg hnot]
  have hG0 : G 0 = T := by simp [G, hlayer0, T]
  have hT_pos : 1 ≤ T :=
    Finset.one_le_prod' fun p hp => (hodd p (Finset.mem_filter.mp hp).1).1.one_le
  have hstep : ∀ j, 2 * G (j + 1) ≤ G j + 1 := by
    intro j
    let children : ℕ → Finset ℕ := fun r => (layer (j + 1)).filter (fun p => parent p = r)
    have hbi : layer (j + 1) = (layer j).biUnion children := by
      ext p
      simp only [Finset.mem_biUnion, children, Finset.mem_filter]
      constructor
      · intro hp
        have hpV : p ∈ V := (Finset.mem_filter.mp hp).1
        have hdep : forestDepth V p = j + 1 := (Finset.mem_filter.mp hp).2
        have hex : p ∈ V ∧ ∃ r ∈ V, p < r ∧ p ∣ 1 + r := by
          by_contra hnot
          rw [forestDepth, dif_neg hnot] at hdep
          exact Nat.zero_ne_add_one j hdep
        have hspec := Classical.choose_spec hex.2
        have hpar : parent p = Classical.choose hex.2 := dif_pos hex
        have hdep_par : forestDepth V (parent p) = j := by
          rw [forestDepth, dif_pos hex] at hdep
          rw [hpar]
          omega
        exact ⟨parent p, Finset.mem_filter.mpr ⟨hpar ▸ hspec.1, hdep_par⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    have hdisj : Set.PairwiseDisjoint (layer j : Set ℕ) children := by
      intro r₁ _ r₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact hne (h1.symm.trans h2)
    have hGsucc : G (j + 1) = ∏ r ∈ layer j, ∏ p ∈ children r, p := by
      simp only [G]
      rw [hbi, Finset.prod_biUnion hdisj]
    have hchild_le : ∀ r ∈ layer j, (∏ p ∈ children r, p) ≤ (r + 1) / 2 := by
      intro r hr
      have hrV : r ∈ V := (Finset.mem_filter.mp hr).1
      have hrodd : Odd r := (hodd r hrV).1.odd_of_ne_two (hodd r hrV).2
      have hr_pos : 0 < (r + 1) / 2 := by
        obtain ⟨k, hk⟩ := hrodd
        omega
      have hdvd : (∏ p ∈ children r, p) ∣ (r + 1) / 2 := by
        apply prod_primes_dvd_of_dvd
        · intro p hp
          exact (hodd p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        · intro p hp
          have hp_layer : p ∈ layer (j + 1) := (Finset.mem_filter.mp hp).1
          have hpar_eq : parent p = r := (Finset.mem_filter.mp hp).2
          have hpV : p ∈ V := (Finset.mem_filter.mp hp_layer).1
          have hdep : forestDepth V p = j + 1 := (Finset.mem_filter.mp hp_layer).2
          have hex : p ∈ V ∧ ∃ s ∈ V, p < s ∧ p ∣ 1 + s := by
            by_contra hnot
            rw [forestDepth, dif_neg hnot] at hdep
            exact Nat.zero_ne_add_one j hdep
          have hspec := Classical.choose_spec hex.2
          have hpar : parent p = Classical.choose hex.2 := dif_pos hex
          have hpdvd : p ∣ r + 1 := by
            rw [Nat.add_comm, ← hpar_eq, hpar]
            exact hspec.2.2
          have h2eq : r + 1 = 2 * ((r + 1) / 2) := by
            obtain ⟨k, hk⟩ := hrodd
            omega
          rw [h2eq] at hpdvd
          have hcop : Nat.Coprime p 2 :=
            (Nat.coprime_primes (hodd p hpV).1 Nat.prime_two).mpr (hodd p hpV).2
          exact hcop.dvd_of_dvd_mul_left hpdvd
      exact Nat.le_of_dvd hr_pos hdvd
    have hprod_le : G (j + 1) ≤ ∏ r ∈ layer j, ((r + 1) / 2) := by
      rw [hGsucc]
      exact Finset.prod_le_prod' hchild_le
    have hfold := odd_fold_finset (layer j) fun r hr =>
      (hodd r (Finset.mem_filter.mp hr).1).1.odd_of_ne_two (hodd r (Finset.mem_filter.mp hr).1).2
    exact le_trans (Nat.mul_le_mul_left 2 hprod_le) hfold
  have hdec : ∀ j, 2 ^ j * (G j - 1) ≤ T - 1 := by
    intro j
    simpa [hG0] using layer_decay G hstep j
  have hdep_lt : ∀ p ∈ V, forestDepth V p < T := by
    intro p hpV
    by_contra hge
    have hge' : T ≤ forestDepth V p := Nat.le_of_not_lt hge
    set j := forestDepth V p
    have hpow : T < 2 ^ j := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hge')
    have hGj : 2 ^ j * (G j - 1) ≤ T - 1 := hdec j
    have hGj1 : G j - 1 = 0 := by
      by_contra hne
      have h1 : 1 ≤ G j - 1 := Nat.one_le_iff_ne_zero.mpr hne
      have h2 : 2 ^ j ≤ 2 ^ j * (G j - 1) := Nat.le_mul_of_pos_right _ h1
      omega
    have hp_mem : p ∈ layer j := Finset.mem_filter.mpr ⟨hpV, rfl⟩
    have hp_le : p ≤ G j := by
      have hprod_pos : 1 ≤ ∏ q ∈ (layer j).erase p, q :=
        Finset.one_le_prod' fun q hq =>
          (hodd q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1).1.one_le
      have hmul : G j = p * ∏ q ∈ (layer j).erase p, q := by
        simp only [G]
        exact (Finset.mul_prod_erase (layer j) id hp_mem).symm
      rw [hmul]
      exact Nat.le_mul_of_pos_right p hprod_pos
    have hp2 : 2 ≤ p := (hodd p hpV).1.two_le
    omega
  have hV_eq : V = (Finset.range T).biUnion layer := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, layer, Finset.mem_filter]
    constructor
    · intro hpV
      exact ⟨forestDepth V p, hdep_lt p hpV, hpV, rfl⟩
    · rintro ⟨_, _, hpV, _⟩
      exact hpV
  have hdisj : Set.PairwiseDisjoint (Finset.range T : Set ℕ) layer := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hG_le : ∀ j, G j ≤ T := by
    intro j
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : G j - 1 ≤ 2 ^ j * (G j - 1) := Nat.le_mul_of_pos_left _ h1
    have h3 : 2 ^ j * (G j - 1) ≤ T - 1 := hdec j
    omega
  calc
    ∏ p ∈ V, p = ∏ j ∈ Finset.range T, G j := by
      rw [hV_eq, Finset.prod_biUnion hdisj]
    _ ≤ ∏ _j ∈ Finset.range T, T := Finset.prod_le_prod' fun j _ => hG_le j
    _ = T ^ T := by simp

/-- Boundary targets of `V = U.filter L` linearly supplied by a simple odd prime `r ∈ S \ V`. -/
def H1 : Prop := by
  classical
  exact
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let a := n.factorization 2
      let z := 2^a+1
      let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
      let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
      let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
      let V := U.filter L
      let Roots := V.filter (fun p => ∀ r ∈ V, p < r → ¬ p ∣ 1+r)
      let RootsS := Roots.filter (fun p => ∃ r ∈ S, r ∉ V ∧ p < r ∧ p ∣ 1+r)
      4 ≤ S.card → 0 < a →
      (∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n) →
      (∀ p ∈ V, ∃ r ∈ n.primeFactors.erase 2,
        p < r ∧ p ∣ 1+r^n.factorization r ∧ p ∣ 1+r) →
      (∏ p ∈ RootsS, p) ≤ B

/-- Boundary targets of `V = U.filter L` linearly supplied by a repeated odd-exponent prime `r ∉ V`. -/
def H2 : Prop := by
  classical
  exact
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let a := n.factorization 2
      let z := 2^a+1
      let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
      let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
      let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
      let V := U.filter L
      let Roots := V.filter (fun p => ∀ r ∈ V, p < r → ¬ p ∣ 1+r)
      let RootsR := Roots.filter (fun p =>
        ∃ r ∈ n.primeFactors.erase 2, r ∉ V ∧ 3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
          p < r ∧ p ∣ 1+r^n.factorization r ∧ p ∣ 1+r)
      4 ≤ S.card → 0 < a →
      (∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n) →
      (∀ p ∈ V, ∃ r ∈ n.primeFactors.erase 2,
        p < r ∧ p ∣ 1+r^n.factorization r ∧ p ∣ 1+r) →
      (∏ p ∈ RootsR, p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3.H1 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3.H1
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  set M := max 1 (B₁ * B₂)
  refine ⟨M ^ M, ?_⟩
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set a := n.factorization 2
  set z := 2 ^ a + 1
  set Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  set U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
  set L : ℕ → Prop := fun p => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1 + r ^ n.factorization r ∧ p ∣ 1 + r
  set V := U.filter L
  intro hS ha hU hV
  set Roots := V.filter (fun p => ∀ r ∈ V, p < r → ¬ p ∣ 1 + r)
  set RootsS := Roots.filter (fun p => ∃ r ∈ S, r ∉ V ∧ p < r ∧ p ∣ 1 + r)
  set RootsR := Roots.filter (fun p =>
    ∃ r ∈ n.primeFactors.erase 2, r ∉ V ∧ 3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
      p < r ∧ p ∣ 1 + r ^ n.factorization r ∧ p ∣ 1 + r)
  have hoddV : ∀ p ∈ V, p.Prime ∧ p ≠ 2 := by
    intro p hpV
    have hpz : p ∈ z.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hpV).1).1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpz
    have hd : p ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hpz
    refine ⟨hp, ?_⟩
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    omega
  have hsub : Roots ⊆ RootsS ∪ RootsR := by
    intro p hpR
    have hpV : p ∈ V := (Finset.mem_filter.mp hpR).1
    have hno : ∀ r ∈ V, p < r → ¬ p ∣ 1 + r := (Finset.mem_filter.mp hpR).2
    obtain ⟨r, hr_mem, hlt, hpow, hlin⟩ := hV p hpV
    have hr_notV : r ∉ V := fun hrV => hno r hrV hlt hlin
    have hr_pf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr_mem
    have hr_ne2 : r ≠ 2 := (Finset.mem_erase.mp hr_mem).1
    have he_pos : 1 ≤ n.factorization r := by
      have hne0 : n.factorization r ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      omega
    have he_odd : Odd (n.factorization r) :=
      odd_of_dvd_one_add_pow (hoddV p hpV).1 (hoddV p hpV).2 hlin hpow
    rw [Finset.mem_union]
    by_cases he1 : n.factorization r = 1
    · left
      exact Finset.mem_filter.mpr ⟨hpR, r, Finset.mem_filter.mpr ⟨hr_pf, hr_ne2, he1⟩, hr_notV, hlt, hlin⟩
    · right
      have he3 : 3 ≤ n.factorization r := by
        obtain ⟨k, hk⟩ := he_odd
        omega
      exact Finset.mem_filter.mpr ⟨hpR, r, hr_mem, hr_notV, he3, he_odd, hlt, hpow, hlin⟩
  have hT_le_union : ∏ p ∈ Roots, p ≤ ∏ p ∈ RootsS ∪ RootsR, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
      have hpR : p ∈ Roots := by
        rcases Finset.mem_union.mp hp with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      exact (hoddV p (Finset.mem_filter.mp hpR).1).1.one_le
  have hunion_le : ∏ p ∈ RootsS ∪ RootsR, p ≤ (∏ p ∈ RootsS, p) * (∏ p ∈ RootsR, p) := by
    have hmul := Finset.prod_union_inter (s₁ := RootsS) (s₂ := RootsR) (f := id)
    have hinter : 1 ≤ ∏ p ∈ RootsS ∩ RootsR, p :=
      Finset.one_le_prod' fun p hp =>
        (hoddV p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1).1).1.one_le
    calc
      ∏ p ∈ RootsS ∪ RootsR, p ≤ (∏ p ∈ RootsS ∪ RootsR, p) * (∏ p ∈ RootsS ∩ RootsR, p) :=
        Nat.le_mul_of_pos_right _ hinter
      _ = (∏ p ∈ RootsS, p) * (∏ p ∈ RootsR, p) := hmul
  have hB1 : ∏ p ∈ RootsS, p ≤ B₁ := hB₁ n hn hS ha hU hV
  have hB2 : ∏ p ∈ RootsR, p ≤ B₂ := hB₂ n hn hS ha hU hV
  set T := ∏ p ∈ Roots, p
  have hT_le_M : T ≤ M :=
    le_trans (le_trans hT_le_union hunion_le) (le_trans (Nat.mul_le_mul hB1 hB2) (le_max_right 1 _))
  have hM_pos : 1 ≤ M := le_max_left 1 _
  have hTT_le_MM : T ^ T ≤ M ^ M :=
    le_trans (Nat.pow_le_pow_left hT_le_M T) (Nat.pow_le_pow_right hM_pos hT_le_M)
  exact le_trans (forest_prod_le hoddV) hTT_le_MM

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R2
