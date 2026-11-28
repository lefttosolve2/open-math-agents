import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2

Credit: @saientropy

Disjoint shift-forest and sink-pair reduction for a seed-shift fork of step
`Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1`.

Let `q ∈ S` divide `2^a + 1` with distinct primes `p, r ∈ S` dividing `1 + q`.
Direct each prime `x ∈ S` to every prime `y ∈ S` dividing `1 + x`. Because `x, y` are odd primes,
`2 * y` divides `1 + x` so `y < x` (strict descent). Because the balance equation
`u * ∏_{s ∈ S} (1 + s) = 2 * b * ∏_{s ∈ S} s` is squarefree on the simple support `S` outside `c`,
every `y ∈ S` has at most one parent `x ∈ S` (forest property). Consequently the reachable
subtrees below `p` and `r` are vertex-disjoint. Strong descent inside `S` terminates at a sink
`t ∈ S` whose odd shifted part `ordCompl[2] (1 + t)` divides `c`. Thus `p` and `r` reach two
distinct sinks `t₁ ≠ t₂` in `S`.

`H1` bounds `min t₁ t₂` for these two distinct disjoint-subtree sinks (strictly weaker than the
target since `t₁ ≤ p` and `t₂ ≤ r`).
`H2` propagates a sink bound `t ≤ M` in a fork-child subtree up to `min p r ≤ B` (also strictly
weaker than the target).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1 (odd_sq_dvd_lhs_dvd_core mem_S_of_dvd_succ)

/-- Uniform bound on the smaller of two distinct sinks reached in the disjoint shift subtrees
below a seed-shift fork. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q →
        ∀ t₁ t₂ : ℕ, t₁ ∈ S → t₂ ∈ S → t₁ ≠ t₂ →
          ordCompl[2] (1 + t₁) ∣ c → ordCompl[2] (1 + t₂) ∣ c →
          Relation.ReflTransGen (fun x y => y ∈ S ∧ y ∣ 1 + x) p t₁ →
          Relation.ReflTransGen (fun x y => y ∈ S ∧ y ∣ 1 + x) r t₂ →
          min t₁ t₂ ≤ M

/-- Uniform bound on the smaller fork child once its shift subtree reaches a sink below M. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ M : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q →
        ∀ t ∈ S, t ≤ M → ordCompl[2] (1 + t) ∣ c →
          Relation.ReflTransGen (fun x y => y ∈ S ∧ y ∣ 1 + x) p t →
          min p r ≤ B

lemma ne_two_of_mem {a c x : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (hx : x ∈ S) : x ≠ 2 := by
  intro h
  subst h
  have h2 : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  exact (hS 2 hx).2 h2

lemma not_dvd_core_of_mem {a c x : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (hx : x ∈ S) : ¬ x ∣ c :=
  fun h => (hS x hx).2 (dvd_mul_of_dvd_right h (2 ^ a))

lemma shift_lt {x y : ℕ} (hx : x.Prime) (hx2 : x ≠ 2)
    (hy : y.Prime) (hy2 : y ≠ 2) (hdvd : y ∣ 1 + x) : y < x := by
  have h2x : 2 ∣ 1 + x := by
    have hodd : Odd x := hx.odd_of_ne_two hx2
    simpa [add_comm] using (hodd.add_odd odd_one).two_dvd
  have hcop : Nat.Coprime 2 y := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hy2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hy).mp h).symm
  have h2y : 2 * y ∣ 1 + x := hcop.mul_dvd_of_dvd_of_dvd h2x hdvd
  have hle : 2 * y ≤ 1 + x := Nat.le_of_dvd (by omega) h2y
  have hy3 : 3 ≤ y := by have := hy.two_le; omega
  omega

lemma shift_unique_parent {a c x₁ x₂ y : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hy : y ∈ S)
    (hd₁ : y ∣ 1 + x₁) (hd₂ : y ∣ 1 + x₂) : x₁ = x₂ := by
  classical
  by_contra hne
  have hx₂' : x₂ ∈ S.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂⟩
  have hprod : (1 + x₁) * (1 + x₂) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + p) hx₁,
        ← Finset.mul_prod_erase (S.erase x₁) (fun p => 1 + p) hx₂']
    exact ⟨∏ p ∈ (S.erase x₁).erase x₂, (1 + p), by ring⟩
  have hsq : y ^ 2 ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) := by
    have hmul : y ^ 2 ∣ (1 + x₁) * (1 + x₂) := by
      simpa [pow_two] using mul_dvd_mul hd₁ hd₂
    exact (hmul.trans hprod).mul_left _
  have hyc : y ∣ c := odd_sq_dvd_lhs_dvd_core hS heq (hS y hy).1 (ne_two_of_mem ha hS hy) hsq
  exact not_dvd_core_of_mem hS hy hyc

lemma reach_mem_and_le {a c x y : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hx : x ∈ S)
    (hxy : Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) x y) :
    y ∈ S ∧ y ≤ x := by
  induction hxy with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ huv ih =>
    have hlt := shift_lt (hS _ ih.1).1 (ne_two_of_mem ha hS ih.1)
      (hS _ huv.1).1 (ne_two_of_mem ha hS huv.1) huv.2
    exact ⟨huv.1, le_trans (le_of_lt hlt) ih.2⟩

lemma common_descendant_comparable {a c x y w : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (hx : x ∈ S) (hy : y ∈ S)
    (hxw : Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) x w)
    (hyw : Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) y w) :
    Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) x y ∨
      Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) y x := by
  induction hxw generalizing y with
  | refl => exact Or.inr hyw
  | @tail u z hxu huz ih =>
    cases hyw with
    | refl => exact Or.inl (hxu.tail huz)
    | @tail v _ hyv hvz =>
      have huS : u ∈ S := (reach_mem_and_le ha hS hx hxu).1
      have hvS : v ∈ S := (reach_mem_and_le ha hS hy hyv).1
      have huv : u = v := shift_unique_parent ha hS heq huS hvS huz.1 huz.2 hvz.2
      subst huv
      exact ih hy hyv

lemma not_reach_of_fork {a c q p r : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (heq : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hq : q ∈ S) (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r) (hpr : p * r ∣ 1 + q) :
    ¬ Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) p r := by
  intro hreach
  cases hreach with
  | refl => exact hne rfl
  | @tail u _ hpu hur =>
    have hu := reach_mem_and_le ha hS hp hpu
    have hpr_le : p * r ≤ 1 + q := Nat.le_of_dvd (by omega) hpr
    have hp3 : 3 ≤ p := by have := (hS p hp).1.two_le; have := ne_two_of_mem ha hS hp; omega
    have hr3 : 3 ≤ r := by have := (hS r hr).1.two_le; have := ne_two_of_mem ha hS hr; omega
    have hpq : p < q := by nlinarith
    have huq : u ≠ q := by omega
    have hrq : r ∣ 1 + q := (dvd_mul_left r p).trans hpr
    exact huq (shift_unique_parent ha hS heq hu.1 hq hr hur.2 hrq)

lemma disjoint_fork_subtrees {a c q p r w : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (heq : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hq : q ∈ S) (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r) (hpr : p * r ∣ 1 + q)
    (hpw : Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) p w)
    (hrw : Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) r w) : False := by
  rcases common_descendant_comparable ha hS heq hp hr hpw hrw with h1 | h2
  · exact not_reach_of_fork ha hS heq hq hp hr hne hpr h1
  · exact not_reach_of_fork ha hS heq hq hr hp (Ne.symm hne) (by simpa [mul_comm] using hpr) h2

lemma exists_sink_reachable {a c : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (heq : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    {x : ℕ} (hx : x ∈ S) :
    ∃ t ∈ S, ordCompl[2] (1 + t) ∣ c ∧
      Relation.ReflTransGen (fun u v => v ∈ S ∧ v ∣ 1 + u) x t := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    let d := ordCompl[2] (1 + x)
    by_cases hchild : ∃ y : ℕ, y.Prime ∧ y ∣ d ∧ ¬ y ∣ c
    · obtain ⟨y, hy, hyd, hyc⟩ := hchild
      have hy2 : y ≠ 2 := by
        intro h2
        subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + x ≠ 0) hyd
      have hy1x : y ∣ 1 + x := hyd.trans (Nat.ordCompl_dvd (1 + x) 2)
      have hyS : y ∈ S := mem_S_of_dvd_succ hS heq hx hy hy2 hyc hy1x
      have hlt : y < x := shift_lt (hS x hx).1 (ne_two_of_mem ha hS hx) hy hy2 hy1x
      obtain ⟨t, htS, htc, hyt⟩ := ih y hlt hyS
      exact ⟨t, htS, htc, Relation.ReflTransGen.head ⟨hyS, hy1x⟩ hyt⟩
    · push Not at hchild
      have hd_dvd_bal : d ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
        rw [← heq]
        exact ((Nat.ordCompl_dvd (1 + x) 2).trans
          (Finset.dvd_prod_of_mem (fun s => 1 + s) hx)).mul_left _
      have hcop2 : d.Coprime (2 * 2 ^ a) := by
        have h2 : d.Coprime 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + x ≠ 0))).symm
        exact h2.mul_right (h2.pow_right a)
      have hcopS : d.Coprime (∏ s ∈ S, s) := by
        refine Nat.coprime_prod_right_iff.mpr fun s hs => ?_
        exact ((hS s hs).1.coprime_iff_not_dvd.mpr fun hsd =>
          not_dvd_core_of_mem hS hs (hchild s (hS s hs).1 hsd)).symm
      have hd_dvd_c : d ∣ c := by
        have hrew : (2 * (2 ^ a * c)) * ∏ s ∈ S, s = ((2 * 2 ^ a) * ∏ s ∈ S, s) * c := by ring
        rw [hrew] at hd_dvd_bal
        exact (hcop2.mul_right hcopS).dvd_of_dvd_mul_left hd_dvd_bal
      exact ⟨x, hx, hd_dvd_c, Relation.ReflTransGen.refl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨M, hM⟩ := h1 c hc hpow
  obtain ⟨B, hB⟩ := h2 c hc hpow M
  refine ⟨B, fun a S ha hSc hSI hS hbal q hqS hqseed p r hp hr hpS hrS hne hpr => ?_⟩
  obtain ⟨t₁, ht₁S, ht₁c, hpt₁⟩ := exists_sink_reachable ha hS hbal hpS
  obtain ⟨t₂, ht₂S, ht₂c, hrt₂⟩ := exists_sink_reachable ha hS hbal hrS
  have htne : t₁ ≠ t₂ := fun h =>
    disjoint_fork_subtrees ha hS hbal hqS hpS hrS hne hpr hpt₁ (h ▸ hrt₂)
  have hmin : min t₁ t₂ ≤ M :=
    hM a S ha hSc hSI hS hbal q hqS hqseed p r hp hr hpS hrS hne hpr
      t₁ t₂ ht₁S ht₂S htne ht₁c ht₂c hpt₁ hrt₂
  rcases le_total t₁ t₂ with hle | hle
  · have ht₁M : t₁ ≤ M := by rwa [min_eq_left hle] at hmin
    exact hB a S ha hSc hSI hS hbal q hqS hqseed p r hp hr hpS hrS hne hpr
      t₁ ht₁S ht₁M ht₁c hpt₁
  · have ht₂M : t₂ ≤ M := by rwa [min_eq_right hle] at hmin
    have hres := hB a S ha hSc hSI hS hbal q hqS hqseed r p hr hp hrS hpS (Ne.symm hne)
      (by simpa [mul_comm] using hpr) t₂ ht₂S ht₂M ht₂c hrt₂
    rwa [min_comm] at hres

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2
