import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1`.
All three abundance windows are closed by a single kernel-checked branch-and-bound
tree over the simple-prime successor graph (359 total nodes across all three windows,
using Graham path charging and trial division by small prime factors).
-/

namespace OMA.P_Erdos1052_R2H2R1H1
open Finset
open scoped BigOperators

def ab (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
def loss (p : ℕ) : ℚ := 1 / ((p : ℚ) + 1)
def pathWeight (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)

def parents (p : ℕ) : Finset ℕ := (p + 1).primeFactors.filter (3 < ·)

def supplier (p : ℕ) : ℕ :=
  if h : (parents p).Nonempty then (parents p).min' h else 1

theorem parent_spec (p : ℕ) (hne : supplier p ≠ 1) :
    (supplier p).Prime ∧ 3 < supplier p ∧ supplier p ∣ p + 1 := by
  by_cases h : (parents p).Nonempty
  · simp only [supplier, dif_pos h]
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem (parents p) h)
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt, Nat.dvd_of_mem_primeFactors hm⟩
  · simp [supplier, h] at hne

theorem no_supplier (p : ℕ) (h : supplier p = 1) :
    ∀ q, q.Prime → 3 < q → ¬ q ∣ p + 1 := by
  intro q hq hq3 hdiv
  have hmem : q ∈ parents p := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq, hdiv, by omega⟩, hq3⟩
  have hne : (parents p).Nonempty := ⟨q, hmem⟩
  have hlt := (Finset.mem_filter.mp (Finset.min'_mem (parents p) hne)).2
  simp only [supplier, dif_pos hne] at h
  omega

theorem two_mul_le {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have heven : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd heven hd)

theorem two_pow_of_no_odd_prime {p : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ p + 1) : ∃ j : ℕ, p + 1 = 2 ^ j := by
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq hd
  by_contra hq2
  exact h q hq hq2 hd

structure Graph (T : Finset ℕ) (forb : List ℕ) : Prop where
  prime : ∀ p ∈ T, p.Prime ∧ 3 < p
  avoid : ∀ p ∈ T, p ∉ forb
  step : ∀ q, q.Prime → 3 < q → ∀ p ∈ T, q ∣ p + 1 → q ∈ T
  single : ∀ q, q.Prime → 3 < q → ∀ p ∈ T, ∀ r ∈ T, q ∣ p + 1 → q ∣ r + 1 → p = r
  sq : ∀ q, q.Prime → 3 < q → ∀ p ∈ T, ¬ q ^ 2 ∣ p + 1

theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0 < K → (∀ r ∈ R, K < r ∧ ∃ j : ℕ, r + 1 = 2 ^ j) →
    (∑ r ∈ R, 2 * pathWeight r) ≤ 4 / (K : ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r ∈ R := Finset.min'_mem _ _
      obtain ⟨hkr, j, hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2 * K < s ∧ ∃ e : ℕ, s + 1 = 2 ^ e := by
        intro s hs
        obtain ⟨hne, hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_, e, he⟩ := prop s hsR
        have hlt : r < s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2 : ℕ) ^ j < 2 ^ e := by omega
        have je : j < e := by
          by_contra hge
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) (by omega))
        have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ e by omega)
        rw [pow_succ, ← hj, ← he] at le
        exact ⟨by omega, e, he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2 * K) (by omega) rest
      have kr : (K : ℚ) + 1 ≤ r := by exact_mod_cast (show K + 1 ≤ r by omega)
      have kpos : 0 < (K : ℚ) := by exact_mod_cast hk
      have root : 2 * pathWeight r ≤ 2 / (K : ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4 / (2 * (K : ℚ)) = 2 / K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
      positivity

structure Prefix (P Q : Finset ℕ) (F : List ℕ) (x b : ℕ) : Prop where
  sub : Q ⊆ P
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3 < s → s ∣ p + 1 → s ∈ F
  remaining : ∑ p ∈ P \ Q, (p + 1).factorization 3 ≤ b

theorem charged_sum {T F : Finset ℕ} (g : ℕ → ℕ) (v w r : ℕ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : w 1 = 0)
    (hparent : ∀ p ∈ T, g p ≠ 1 → g p ∈ T ∪ F)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p ≠ 1 → g p = g q → p = q)
    (hlocal : ∀ p ∈ T, v p + w p ≤ r p + w (g p)) :
    (∑ p ∈ T, v p) ≤ (∑ p ∈ T, r p) + ∑ s ∈ F, w s := by
  classical
  let S := T.filter (fun p => g p ≠ 1)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hfilter : ∑ p ∈ T, w (g p) = ∑ p ∈ S, w (g p) := by
    symm
    apply Finset.sum_subset hST
    intro p hp hn
    have eq : g p = 1 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp, h⟩)
    rw [eq, hw1]
  have hsub : S.image g ⊆ T ∪ F := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hparent p (hST hp) (Finset.mem_filter.mp hp).2
  have himage : ∑ p ∈ S.image g, w p = ∑ p ∈ S, w (g p) := by
    apply Finset.sum_image
    intro p hp q hq eq
    exact hinj p (hST hp) q (hST hq) (Finset.mem_filter.mp hp).2 eq
  have hmass : ∑ p ∈ T, w (g p) ≤ (∑ p ∈ T, w p) + ∑ s ∈ F, w s := by
    rw [hfilter, ← himage]
    calc
      _ ≤ ∑ p ∈ T ∪ F, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ _ := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p _ _ => hw p))
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib] at h
  linarith

theorem loss_sum {P Q F x b K forb} (D : Graph P forb) (S : Prefix P Q F x b)
    (hk : 0 < K) (cut : ∀ p ∈ P \ Q, K < p) :
    (∑ p ∈ P \ Q, loss p) ≤ (2 * ((F.length : ℚ) + b) + 4) / K := by
  classical
  let T := P \ Q
  let w (p : ℕ) : ℚ := if p = 1 then 0 else if p ∈ T then pathWeight p else 2 / (K : ℚ)
  let pure (p : ℕ) : Prop := supplier p = 1 ∧ (p + 1).factorization 3 = 0
  let r (p : ℕ) : ℚ := ((p + 1).factorization 3 : ℚ) * (2 / (K : ℚ)) +
    if pure p then 2 * pathWeight p else 0
  have kpos : 0 < (K : ℚ) := by exact_mod_cast hk
  have ps {p : ℕ} (hp : p ∈ T) := D.prime p (Finset.mem_sdiff.mp hp).1
  have wk (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]
    split
    · rfl
    · split
      · rename_i h
        have gt : 3 < (p : ℚ) := by exact_mod_cast (ps h).2
        unfold pathWeight
        exact one_div_nonneg.mpr (by linarith)
      · positivity
  have inside {p : ℕ} (hp : p ∈ T) : w p = pathWeight p := by
    have g := (ps hp).2
    simp [w, hp, show p ≠ 1 by omega]
  have pospath {p : ℕ} (hp : p ∈ T) : 0 ≤ pathWeight p := inside hp ▸ wk p
  have rootpos (p : ℕ) (hp : p ∈ T) : 0 ≤ r p := by
    dsimp only [r]
    split <;> have := pospath hp <;> positivity
  have ht (p : ℕ) (hp : p ∈ T) (hne : supplier p ≠ 1) :
      supplier p ∈ T ∪ F.toFinset := by
    obtain ⟨pr, gt, dv⟩ := parent_spec p hne
    by_cases qin : supplier p ∈ Q
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (S.available p hp _ qin pr gt dv))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨D.step _ pr gt p (Finset.mem_sdiff.mp hp).1 dv, qin⟩)
  have inj (p : ℕ) (hp : p ∈ T) (q : ℕ) (hq : q ∈ T) (hn : supplier p ≠ 1)
      (he : supplier p = supplier q) : p = q := by
    obtain ⟨pr, gt, dv⟩ := parent_spec p hn
    exact D.single _ pr gt p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 dv
      (he ▸ (parent_spec q (he ▸ hn)).2.2)
  have edge (p : ℕ) (hp : p ∈ T) : loss p + w p ≤ r p + w (supplier p) := by
    have gt : 3 < (p : ℚ) := by exact_mod_cast (ps hp).2
    have pk : (K : ℚ) + 1 ≤ p := by exact_mod_cast (show K + 1 ≤ p from cut p hp)
    have one : loss p ≤ pathWeight p := by
      unfold loss pathWeight
      apply one_div_le_one_div_of_le (by linarith) (by linarith)
    have kk : 2 * pathWeight p ≤ 2 / (K : ℚ) := by
      rw [pathWeight, mul_one_div]
      apply (div_le_div_iff₀ (by linarith) kpos).2
      linarith
    rw [inside hp]
    by_cases hs : supplier p = 1
    · by_cases hz : (p + 1).factorization 3 = 0
      · simp [w, r, pure, hs, hz]
        linarith
      · have c1 : 1 ≤ ((p + 1).factorization 3 : ℚ) := by
          exact_mod_cast (show 1 ≤ (p + 1).factorization 3 by omega)
        have c := le_mul_of_one_le_left (by positivity : 0 ≤ 2 / (K : ℚ)) c1
        simp [w, r, pure, hs, hz]
        linarith
    · have non := rootpos p hp
      have bound : 2 * pathWeight p ≤ w (supplier p) := by
        by_cases hT : supplier p ∈ T
        · rw [inside hT]
          obtain ⟨pr, hq, dv⟩ := parent_spec p hs
          have two := two_mul_le pr (by omega) (ps hp).1 (by have := (ps hp).2; omega) dv
          have le : 2 * (supplier p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast two
          have gq : 3 < (supplier p : ℚ) := by exact_mod_cast hq
          rw [pathWeight, pathWeight, mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).2
          linarith
        · simpa [w, hs, hT] using kk
      linarith
  have charge := charged_sum (T := T) (F := F.toFinset) supplier loss w r wk (by simp [w]) ht inj edge
  have free (p : ℕ) (hp : p ∈ F.toFinset) : w p ≤ 2 / (K : ℚ) := by
    have ht : p ∉ T := fun h => (Finset.mem_sdiff.mp h).2 (S.free hp)
    by_cases h : p = 1 <;> simp [w, h, ht] <;> positivity
  have fsum := Finset.sum_le_sum free
  simp only [Finset.sum_const, nsmul_eq_mul] at fsum
  have card : (F.toFinset.card : ℚ) ≤ F.length := by exact_mod_cast List.toFinset_card_le F
  have fbound := fsum.trans (mul_le_mul_of_nonneg_right card (by positivity))
  let R := T.filter pure
  have hR (p : ℕ) (hp : p ∈ R) : K < p ∧ ∃ j : ℕ, p + 1 = 2 ^ j := by
    obtain ⟨hT, hs, hz⟩ := Finset.mem_filter.mp hp
    refine ⟨cut p hT, two_pow_of_no_odd_prime ?_⟩
    intro q hq hn hd
    by_cases h3 : q = 3
    · subst q
      have hpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p + 1 ≠ 0) hd
      omega
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, (p + 1).factorization 3) : ℚ) * (2 / (K : ℚ)) + ∑ p ∈ R, 2 * pathWeight p := by
    simp only [r, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.cast_sum, Finset.sum_filter, R]
  have ncost : ((∑ p ∈ T, (p + 1).factorization 3) : ℚ) ≤ b := by exact_mod_cast S.remaining
  have cbound := mul_le_mul_of_nonneg_right ncost (by positivity : 0 ≤ 2 / (K : ℚ))
  rw [rs] at charge
  change (∑ p ∈ T, loss p) ≤ _
  refine (charge.trans (add_le_add (add_le_add cbound ms) fbound)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem loss_product (T : Finset ℕ) :
    1 - (∑ p ∈ T, loss p) ≤ ∏ p ∈ T, (1 - loss p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have lo (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity
    have hi : loss q ≤ 1 := by
      unfold loss
      apply (div_le_iff₀ (by positivity)).2
      simp
    have sum := Finset.sum_nonneg (s := T) (fun p _ => lo p)
    have bound := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (lo q) sum]

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2 * (F.length + b) + 4

theorem tail_bound {P Q F x b K forb} (D : Graph P forb) (S : Prefix P Q F x b)
    (hk : allowance F b < K) (cut : ∀ p ∈ P \ Q, K < p) :
    (∏ p ∈ P \ Q, ab p) ≤ (K : ℚ) / ((K : ℚ) - (allowance F b : ℚ)) := by
  have kpos : 0 < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  have slack : 0 < (K : ℚ) - (allowance F b : ℚ) := by
    exact_mod_cast (sub_pos.mpr (show (allowance F b : ℚ) < K by exact_mod_cast hk))
  have sum : (∑ p ∈ P \ Q, loss p) ≤ (allowance F b : ℚ) / K := by
    simpa [allowance] using loss_sum D S (by omega : 0 < K) cut
  have prodPos : 0 < ∏ p ∈ P \ Q, ab p := Finset.prod_pos fun p hp => by
    have pos : (0 : ℚ) < p := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab
    positivity
  have inv : (∏ p ∈ P \ Q, (1 - loss p)) = (∏ p ∈ P \ Q, ab p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pos : 0 < (p : ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold loss ab
    field_simp
    ring
  have lo := (sub_le_sub_left sum 1).trans (loss_product (P \ Q))
  rw [inv, ← one_div, le_div_iff₀ prodPos] at lo
  apply (le_div_iff₀ slack).2
  field_simp at lo
  linarith

def subsetProducts (cap : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | s :: ss =>
    let rest := subsetProducts cap ss
    rest ++ (rest.map (s * ·)).filter (fun d => decide (d ≤ cap))

theorem subset_complete (cap : ℕ) (F : List ℕ) (U : Finset ℕ) (h : U ⊆ F.toFinset)
    (hpos : ∀ s ∈ U, 0 < s) (hcap : (∏ s ∈ U, s) ≤ cap) :
    (∏ s ∈ U, s) ∈ subsetProducts cap F := by
  classical
  induction F generalizing U with
  | nil =>
    have : U = ∅ := Finset.subset_empty.mp (by simpa using h)
    simp [this, subsetProducts]
  | cons s ss ih =>
    simp only [subsetProducts, List.mem_append, List.mem_filter, List.mem_map]
    by_cases hs : s ∈ U
    · right
      have sub : U.erase s ⊆ ss.toFinset := by
        intro r hr
        obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
        simpa [hne] using h hr
      have hpos' : ∀ r ∈ U.erase s, 0 < r := fun r hr => hpos r (Finset.mem_of_mem_erase hr)
      have hprod : s * ∏ r ∈ U.erase s, r = ∏ r ∈ U, r := Finset.mul_prod_erase U (fun x => x) hs
      have hcap' : (∏ r ∈ U.erase s, r) ≤ cap := by
        have hs1 : 1 ≤ s := hpos s hs
        calc (∏ r ∈ U.erase s, r) = 1 * (∏ r ∈ U.erase s, r) := (one_mul _).symm
          _ ≤ s * (∏ r ∈ U.erase s, r) := Nat.mul_le_mul_right _ hs1
          _ = ∏ r ∈ U, r := hprod
          _ ≤ cap := hcap
      exact ⟨⟨_, ih _ sub hpos' hcap', hprod⟩, decide_eq_true hcap⟩
    · left
      apply ih _ _ hpos hcap
      intro r hr
      have hne : r ≠ s := fun he => hs (he ▸ hr)
      simpa [hne] using h hr

def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | u, t + 1 => if cap < u then [] else u :: doubles cap (2 * u) t

theorem doubles_complete {cap u e t : ℕ} (he : e < t) (hc : 2 ^ e * u ≤ cap) :
    2 ^ e * u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u ≤ cap := (Nat.le_mul_of_pos_left u (by positivity : 0 < 2 ^ e)).trans hc
    rw [doubles, if_neg (by omega : ¬ cap < u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2 ^ (e + 1) * u = 2 ^ e * (2 * u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

def shifts (F : List ℕ) (b K : ℕ) : List (ℕ × ℕ) :=
  (subsetProducts (K + 1) F).flatMap fun d =>
    (List.range (b + 1)).flatMap fun v =>
      (doubles (K + 1) (2 * 3 ^ v * d) ((K + 1).log2 + 1)).map fun y => (y - 1, v)

theorem shift_complete {P Q F x b K p forb} (D : Graph P forb) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p ≤ r) (lim : p ≤ K) :
    (p, (p + 1).factorization 3) ∈ shifts F b K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime, pgt⟩ := D.prime p pP
  have hcost : (p + 1).factorization 3 ≤ b :=
    (Finset.single_le_sum (f := fun i => (i + 1).factorization 3)
      (fun i _ => Nat.zero_le _) hp).trans S.remaining
  have nz : p + 1 ≠ 0 := by omega
  let U := parents p
  have sub : U ⊆ F.toFinset := by
    intro q hq
    obtain ⟨hm, gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have inP := D.step q pr gt p pP dv
    have two := two_mul_le pr (by omega) prime (by omega) dv
    have inQ : q ∈ Q := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨inP, hn⟩)
      omega
    exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)
  have ones (q : ℕ) (hq : q ∈ U) : (p + 1).factorization q = 1 := by
    obtain ⟨hm, gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have ge : 1 ≤ (p + 1).factorization q :=
      (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using dv)
    have lt : ¬ 2 ≤ (p + 1).factorization q := fun hh =>
      D.sq q pr gt p pP ((pr.pow_dvd_iff_le_factorization nz).mpr hh)
    omega
  have not2 : 2 ∉ U := by simp [U, parents]
  have not3 : 3 ∉ U := by simp [U, parents]
  have ext : (p + 1).primeFactors ⊆ insert 2 (insert 3 U) := by
    intro q hq
    have gt := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases e2 : q = 2
    · simp [e2]
    by_cases e3 : q = 3
    · simp [e3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, by omega⟩))
  have big := Finset.prod_subset (f := fun q => q ^ (p + 1).factorization q) ext (by
    intro q _ hq
    have z : (p + 1).factorization q = 0 := Finsupp.notMem_support_iff.mp hq
    simp [z])
  have fac := (Nat.prod_primeFactors_pow_factorization nz).trans big
  rw [Finset.prod_insert (by simp [not2]), Finset.prod_insert not3] at fac
  have expo : (∏ q ∈ U, q ^ (p + 1).factorization q) = ∏ q ∈ U, q :=
    Finset.prod_congr rfl fun q hq => by rw [ones q hq, pow_one]
  rw [expo] at fac
  have even : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have epos : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even)
  obtain ⟨e, ee⟩ : ∃ e, (p + 1).factorization 2 = e + 1 := ⟨(p + 1).factorization 2 - 1, by omega⟩
  rw [ee, pow_succ] at fac
  let u := 2 * 3 ^ ((p + 1).factorization 3) * (∏ q ∈ U, q)
  have eq : 2 ^ e * u = p + 1 := by
    dsimp [u]
    calc 2 ^ e * (2 * 3 ^ (p + 1).factorization 3 * ∏ q ∈ U, q)
        = 2 ^ e * 2 * (3 ^ (p + 1).factorization 3 * ∏ q ∈ U, q) := by ring
      _ = p + 1 := fac.symm
  have nonzero : u ≠ 0 := by intro z; rw [z, mul_zero] at eq; omega
  have ell : e ≤ (K + 1).log2 := (Nat.le_log2 (by omega)).mpr
    ((Nat.le_mul_of_pos_right (2 ^ e) (by omega : 0 < u)).trans (by omega))
  have hUpos : ∀ s ∈ U, 0 < s := fun s hs => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1).pos
  have hUle : (∏ s ∈ U, s) ≤ K + 1 := by
    have h1 : 1 ≤ 2 ^ e * (2 * 3 ^ ((p + 1).factorization 3)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 : (∏ s ∈ U, s) ≤ 2 ^ e * (2 * 3 ^ ((p + 1).factorization 3)) * (∏ s ∈ U, s) := by
      simpa using Nat.mul_le_mul_right (∏ s ∈ U, s) h1
    have h3 : 2 ^ e * (2 * 3 ^ ((p + 1).factorization 3)) * (∏ s ∈ U, s) = p + 1 := by
      rw [mul_assoc]; exact eq
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_, subset_complete (K + 1) F U sub hUpos hUle,
    List.mem_flatMap.mpr ⟨(p + 1).factorization 3, List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_, doubles_complete (by omega : e < (K + 1).log2 + 1) (by omega : 2 ^ e * u ≤ K + 1), by
    change (2 ^ e * u - 1, (p + 1).factorization 3) = (p, (p + 1).factorization 3)
    simp [eq]⟩

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq

def advance (s : State) (z : ℕ × ℕ) : State :=
  let g := Nat.gcd (s.num * (z.1 + 1)) (s.den * z.1)
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1 + 1)))) ++ [z.1],
    s.budget - z.2, (s.num * (z.1 + 1)) / g, (s.den * z.1) / g⟩

structure Fits (P : Finset ℕ) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix P Q s.free s.cut s.budget
  positive : 0 < s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num : ℚ) / s.den

theorem can_advance {P Q s p forb} (D : Graph P forb) (H : Fits P Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p ≤ r) :
    Fits P (insert p Q) (advance s (p, (p + 1).factorization 3)) := by
  obtain ⟨pP, pQ⟩ := Finset.mem_sdiff.mp hp
  have pg := (D.prime p pP).2
  have old {r : ℕ} (hr : r ∈ P \ insert p Q) : r ∈ P \ Q ∧ r ≠ p := by
    rw [Finset.sdiff_insert] at hr
    exact ⟨(Finset.mem_erase.mp hr).2, (Finset.mem_erase.mp hr).1⟩
  have costLe : (p + 1).factorization 3 ≤ s.budget :=
    (Finset.single_le_sum (f := fun i => (i + 1).factorization 3)
      (fun i _ => Nat.zero_le _) hp).trans H.pref.remaining
  have hden_pos : 0 < s.den * p := Nat.mul_pos H.positive (by omega)
  let g := Nat.gcd (s.num * (p + 1)) (s.den * p)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hden_pos
  have hg_dvd_num : g ∣ s.num * (p + 1) := Nat.gcd_dvd_left _ _
  have hg_dvd_den : g ∣ s.den * p := Nat.gcd_dvd_right _ _
  constructor
  · constructor
    · exact Finset.insert_subset pP H.pref.sub
    · intro q hq
      simp only [advance, List.mem_toFinset, List.mem_append, List.mem_filter, List.mem_singleton] at hq
      rcases hq with h | eq
      · exact Finset.mem_insert_of_mem (H.pref.free (List.mem_toFinset.mpr h.1))
      · exact eq ▸ Finset.mem_insert_self _ _
    · intro q hq
      exact lt_of_le_of_ne (least q (old hq).1) (old hq).2.symm
    · intro r hr q hq pr gt dv
      simp only [advance, List.mem_append, List.mem_filter, List.mem_singleton]
      rcases Finset.mem_insert.mp hq with eq | qin
      · exact Or.inr eq
      · left
        refine ⟨H.pref.available r (old hr).1 q qin pr gt dv, ?_⟩
        have no : ¬ q ∣ p + 1 := fun hd => (old hr).2
          (D.single q pr gt r (Finset.mem_sdiff.mp (old hr).1).1 p pP dv hd)
        simp [no]
    · change ∑ r ∈ P \ insert p Q, (r + 1).factorization 3 ≤ s.budget - (p + 1).factorization 3
      rw [Finset.sdiff_insert]
      have eq := Finset.sum_erase_add (P \ Q) (fun r => (r + 1).factorization 3) hp
      have := H.pref.remaining
      omega
  · change 0 < (s.den * p) / g
    exact Nat.div_pos (Nat.le_of_dvd hden_pos hg_dvd_den) hg_pos
  · rw [Finset.prod_insert pQ, H.ratio]
    change ab p * ((s.num : ℚ) / s.den) = (((s.num * (p + 1)) / g : ℕ) : ℚ) / (((s.den * p) / g : ℕ) : ℚ)
    have hnum_eq : ((s.num * (p + 1) / g : ℕ) : ℚ) * (g : ℚ) = (s.num : ℚ) * ((p : ℚ) + 1) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_num
    have hden_eq : ((s.den * p / g : ℕ) : ℚ) * (g : ℚ) = (s.den : ℚ) * (p : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_den
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hdg_pos : 0 < (s.den * p) / g := Nat.div_pos (Nat.le_of_dvd hden_pos hg_dvd_den) hg_pos
    have hdgq : (((s.den * p) / g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdg_pos.ne'
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hsdq : (s.den : ℚ) ≠ 0 := by exact_mod_cast H.positive.ne'
    unfold ab
    field_simp [hpq, hsdq, hdgq]
    have hmul := congrArg (fun x => x * (g : ℚ)) (rfl : ((s.num * (p + 1) / g : ℕ) : ℚ) = _)
    nlinarith [hnum_eq, hden_eq]

def properFactor (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ d ∣ q)

def smallFactors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 241, 379, 383, 421, 761, 1103]

def keep (forb : List ℕ) (s : State) (q : ℕ) : Bool :=
  decide (s.cut < q ∧ q ∉ forb) && !(smallFactors.any (properFactor q))

theorem keep_prime {P Q s p forb} (D : Graph P forb) (H : Fits P Q s) (hp : p ∈ P \ Q) :
    keep forb s p = true := by
  obtain ⟨pP, _⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d = false := by
    apply decide_eq_false
    rintro ⟨gt, lt, dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq | eq <;> omega
  have h : s.cut < p ∧ p ∉ forb := ⟨H.pref.cut p hp, D.avoid p pP⟩
  simp [keep, h, no]

def above (hiN wD : ℕ) (s : State) : Bool := decide (hiN * s.den < wD * s.num)

def threshold (loN wD : ℕ) (s : State) : ℕ :=
  max s.cut (allowance s.free s.budget * loN * s.den / (loN * s.den - wD * s.num) + 1)

def adequate (loN wD : ℕ) (s : State) (k : ℕ) : Bool :=
  decide (allowance s.free s.budget < k ∧ s.num * wD * k < loN * s.den * (k - allowance s.free s.budget))

def branches (forb : List ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget k).filter (fun z => keep forb s z.1)).map (advance s)

def walk (forb : List ℕ) (loN hiN wD : ℕ) : ℕ → State → Bool
  | 0, s => above hiN wD s
  | d + 1, s => above hiN wD s ||
    (let k := threshold loN wD s
     adequate loN wD s k && (branches forb s k).all (walk forb loN hiN wD d))

theorem walk_sound {P forb} (D : Graph P forb) {loN hiN wD : ℕ} (hwD : 0 < wD)
    (hlo : (loN : ℚ) / wD ≤ ∏ p ∈ P, ab p) (hhi : (∏ p ∈ P, ab p) ≤ (hiN : ℚ) / wD)
    (d : ℕ) : ∀ s Q, Fits P Q s → walk forb loN hiN wD d s = true → False := by
  induction d with
  | zero =>
    intro s Q H h
    have test : hiN * s.den < wD * s.num := of_decide_eq_true h
    have den : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
    have wd : 0 < (wD : ℚ) := by exact_mod_cast hwD
    have qt : (hiN : ℚ) / wD < (s.num : ℚ) / s.den := by
      apply (div_lt_div_iff₀ wd den).2
      exact_mod_cast (by simpa [Nat.mul_comm] using test : hiN * s.den < s.num * wD)
    have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
      (fun p _ => by unfold ab; positivity)
      (fun p hp _ => by
        have pos : (0 : ℚ) < p := by exact_mod_cast (D.prime p hp).1.pos
        unfold ab
        apply (le_div_iff₀ pos).2; linarith)
    rw [H.ratio] at hq
    linarith
  | succ d ih =>
    intro s Q H h
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · have test : hiN * s.den < wD * s.num := of_decide_eq_true ha
      have den : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
      have wd : 0 < (wD : ℚ) := by exact_mod_cast hwD
      have qt : (hiN : ℚ) / wD < (s.num : ℚ) / s.den := by
        apply (div_lt_div_iff₀ wd den).2
        exact_mod_cast (by simpa [Nat.mul_comm] using test : hiN * s.den < s.num * wD)
      have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
        (fun p _ => by unfold ab; positivity)
        (fun p hp _ => by
          have pos : (0 : ℚ) < p := by exact_mod_cast (D.prime p hp).1.pos
          unfold ab
          apply (le_div_iff₀ pos).2; linarith)
      rw [H.ratio] at hq
      linarith
    · obtain ⟨valid, cont⟩ := Bool.and_eq_true_iff.mp hb
      let k := threshold loN wD s
      have facts := of_decide_eq_true valid
      change allowance s.free s.budget < k ∧
        s.num * wD * k < loN * s.den * (k - allowance s.free s.budget) at facts
      obtain ⟨hk, num⟩ := facts
      have existsSmall : ∃ p ∈ P \ Q, p ≤ k := by
        by_contra no
        push Not at no
        have bd := tail_bound D H.pref hk no
        have eq := Finset.prod_sdiff (f := ab) H.pref.sub
        rw [H.ratio] at eq
        have pos : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
        have wd : 0 < (wD : ℚ) := by exact_mod_cast hwD
        have ck : (allowance s.free s.budget : ℚ) < k := by exact_mod_cast hk
        have cross : (s.num : ℚ) * wD * k < (loN : ℚ) * s.den * ((k : ℚ) - allowance s.free s.budget) := by
          rw [← Nat.cast_sub hk.le]
          exact_mod_cast num
        have rat : (k : ℚ) / ((k : ℚ) - allowance s.free s.budget) * ((s.num : ℚ) / s.den) < (loN : ℚ) / wD := by
          rw [div_mul_div_comm]
          apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr ck) pos) wd).2
          linarith
        have hmul := (mul_le_mul_of_nonneg_right bd (by positivity : 0 ≤ (s.num : ℚ) / s.den)).trans_lt rat
        rw [eq] at hmul
        linarith
      obtain ⟨p0, hp0, lim0⟩ := existsSmall
      let p := (P \ Q).min' ⟨p0, hp0⟩
      have hp : p ∈ P \ Q := Finset.min'_mem _ _
      have least : ∀ r ∈ P \ Q, p ≤ r := fun r hr => Finset.min'_le _ r hr
      have lim : p ≤ k := (Finset.min'_le _ p0 hp0).trans lim0
      have hmem : advance s (p, (p + 1).factorization 3) ∈ branches forb s k := by
        apply List.mem_map.mpr
        refine ⟨(p, (p + 1).factorization 3), List.mem_filter.mpr ⟨?_, keep_prime D H hp⟩, rfl⟩
        exact shift_complete D H.pref hp least lim
      exact ih _ _ (can_advance D H hp least) (List.all_eq_true.mp cont _ hmem)

def forb1 : List ℕ := [3, 5, 7, 11, 17, 43, 67, 83, 257, 331, 661]
def forb2 : List ℕ := [3, 5, 7, 11, 17, 43, 67, 83, 257, 331, 661, 8191]
def forb3 : List ℕ := [3, 7, 11, 17, 43, 67, 83, 257, 331, 661, 8191]

set_option maxHeartbeats 20000000 in
private theorem checkW1 :
    walk forb1 (9 * 2 ^ 50 - 8) (9 * 2 ^ 50 + 8) (8 * 2 ^ 50) 14 ⟨3, [], 2, 1, 1⟩ = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkW2 :
    walk forb2 (2313 * 2 ^ 50 - 2048) (2313 * 2 ^ 50 + 2048) (2048 * 2 ^ 50) 14 ⟨3, [], 2, 1, 1⟩ = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem checkW3 :
    walk forb3 (81 * 2 ^ 50 - 64) (81 * 2 ^ 50 + 64) (64 * 2 ^ 50) 12 ⟨19, [19], 3, 24, 19⟩ = true := by
  decide +kernel

theorem step : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro T hpr hdisj hstep huniq hsq
  have hgt3 : ∀ p ∈ T, p.Prime ∧ 3 < p := fun p hp => by
    obtain ⟨pr, h2, h3⟩ := hpr p hp
    have := pr.two_le
    exact ⟨pr, by omega⟩
  have hbase_avoid : ∀ p ∈ T, p ∉ ([3, 7, 11, 17, 43, 67, 83, 257, 331, 661] : List ℕ) := by
    intro p hp hmem
    have : p ∈ ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) := by
      simpa using hmem
    exact Finset.disjoint_left.mp hdisj hp this
  have hgraph : ∀ (forb : List ℕ), (∀ p ∈ T, p ∉ forb) → Graph T forb := fun forb hav =>
    ⟨hgt3, hav,
     fun q hq hq3 p hp hd => hstep p hp q hq (by omega) (by omega) hd,
     fun q hq hq3 p hp r hr hdp hdr => huniq q (hstep p hp q hq (by omega) (by omega) hdp) p hp r hr hdp hdr,
     fun q hq hq3 p hp hq2 => hsq p hp q hq (by omega) (by omega) ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2) hq2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hw hwin h5
    have hav : ∀ p ∈ T, p ∉ forb1 := by
      intro p hp hm
      simp only [forb1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase_avoid 3 hp (by decide)
      · exact h5 hp
      · exact hbase_avoid 7 hp (by decide)
      · exact hbase_avoid 11 hp (by decide)
      · exact hbase_avoid 17 hp (by decide)
      · exact hbase_avoid 43 hp (by decide)
      · exact hbase_avoid 67 hp (by decide)
      · exact hbase_avoid 83 hp (by decide)
      · exact hbase_avoid 257 hp (by decide)
      · exact hbase_avoid 331 hp (by decide)
      · exact hbase_avoid 661 hp (by decide)
    have hfit : Fits T ∅ ⟨3, [], 2, 1, 1⟩ := by
      refine ⟨⟨Finset.empty_subset _, by simp, fun p hp => (hgt3 p (Finset.mem_sdiff.mp hp).1).2,
        fun _ _ _ hs => (Finset.notMem_empty _ hs).elim, by simpa using hw⟩, by decide, by simp⟩
    have hlo : ((9 * 2 ^ 50 - 8 : ℕ) : ℚ) / ((8 * 2 ^ 50 : ℕ) : ℚ) ≤ ∏ p ∈ T, ab p := by
      have h1 : ((9 * 2 ^ 50 - 8 : ℕ) : ℚ) / ((8 * 2 ^ 50 : ℕ) : ℚ) = (9 : ℚ) / 8 - 1 / (2 : ℚ) ^ 50 := by
        norm_num
      rw [h1]; exact hwin.1
    have hhi : (∏ p ∈ T, ab p) ≤ ((9 * 2 ^ 50 + 8 : ℕ) : ℚ) / ((8 * 2 ^ 50 : ℕ) : ℚ) := by
      have h1 : ((9 * 2 ^ 50 + 8 : ℕ) : ℚ) / ((8 * 2 ^ 50 : ℕ) : ℚ) = (9 : ℚ) / 8 + 1 / (2 : ℚ) ^ 50 := by
        norm_num
      rw [h1]; exact hwin.2
    exact walk_sound (hgraph forb1 hav) (by positivity) hlo hhi 14 _ ∅ hfit checkW1
  · intro hw hwin h5
    by_contra h8191
    have hav : ∀ p ∈ T, p ∉ forb2 := by
      intro p hp hm
      simp only [forb2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase_avoid 3 hp (by decide)
      · exact h5 hp
      · exact hbase_avoid 7 hp (by decide)
      · exact hbase_avoid 11 hp (by decide)
      · exact hbase_avoid 17 hp (by decide)
      · exact hbase_avoid 43 hp (by decide)
      · exact hbase_avoid 67 hp (by decide)
      · exact hbase_avoid 83 hp (by decide)
      · exact hbase_avoid 257 hp (by decide)
      · exact hbase_avoid 331 hp (by decide)
      · exact hbase_avoid 661 hp (by decide)
      · exact h8191 hp
    have hfit : Fits T ∅ ⟨3, [], 2, 1, 1⟩ := by
      refine ⟨⟨Finset.empty_subset _, by simp, fun p hp => (hgt3 p (Finset.mem_sdiff.mp hp).1).2,
        fun _ _ _ hs => (Finset.notMem_empty _ hs).elim, by simpa using hw⟩, by decide, by simp⟩
    have hlo : ((2313 * 2 ^ 50 - 2048 : ℕ) : ℚ) / ((2048 * 2 ^ 50 : ℕ) : ℚ) ≤ ∏ p ∈ T, ab p := by
      have h1 : ((2313 * 2 ^ 50 - 2048 : ℕ) : ℚ) / ((2048 * 2 ^ 50 : ℕ) : ℚ) =
          (2313 : ℚ) / 2048 - 1 / (2 : ℚ) ^ 50 := by norm_num
      rw [h1]; exact hwin.1
    have hhi : (∏ p ∈ T, ab p) ≤ ((2313 * 2 ^ 50 + 2048 : ℕ) : ℚ) / ((2048 * 2 ^ 50 : ℕ) : ℚ) := by
      have h1 : ((2313 * 2 ^ 50 + 2048 : ℕ) : ℚ) / ((2048 * 2 ^ 50 : ℕ) : ℚ) =
          (2313 : ℚ) / 2048 + 1 / (2 : ℚ) ^ 50 := by norm_num
      rw [h1]; exact hwin.2
    exact walk_sound (hgraph forb2 hav) (by positivity) hlo hhi 14 _ ∅ hfit checkW2
  · intro hw hwin h5 h19
    by_contra h8191
    have hav : ∀ p ∈ T, p ∉ forb3 := by
      intro p hp hm
      simp only [forb3, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase_avoid 3 hp (by decide)
      · exact hbase_avoid 7 hp (by decide)
      · exact hbase_avoid 11 hp (by decide)
      · exact hbase_avoid 17 hp (by decide)
      · exact hbase_avoid 43 hp (by decide)
      · exact hbase_avoid 67 hp (by decide)
      · exact hbase_avoid 83 hp (by decide)
      · exact hbase_avoid 257 hp (by decide)
      · exact hbase_avoid 331 hp (by decide)
      · exact hbase_avoid 661 hp (by decide)
      · exact h8191 hp
    let Q : Finset ℕ := {5, 19}
    have hQsub : Q ⊆ T := by
      intro x hx
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h13 : 13 ∉ T := by
      intro hm
      exact hbase_avoid 7 (hstep 13 hm 7 (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hcut : ∀ p ∈ T \ Q, 19 < p := by
      intro p hp
      obtain ⟨hpT, hpQ⟩ := Finset.mem_sdiff.mp hp
      have hne5 : p ≠ 5 := fun h => hpQ (by simp [Q, h])
      have hne19 : p ≠ 19 := fun h => hpQ (by simp [Q, h])
      have hne7 : p ≠ 7 := fun h => hbase_avoid 7 (h ▸ hpT) (by decide)
      have hne11 : p ≠ 11 := fun h => hbase_avoid 11 (h ▸ hpT) (by decide)
      have hne13 : p ≠ 13 := fun h => h13 (h ▸ hpT)
      have hne17 : p ≠ 17 := fun h => hbase_avoid 17 (h ▸ hpT) (by decide)
      obtain ⟨pr, pgt⟩ := hgt3 p hpT
      by_contra hle
      have hcases : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at pr
    have havail : ∀ p ∈ T \ Q, ∀ s ∈ Q, s.Prime → 3 < s → s ∣ p + 1 → s ∈ ([19] : List ℕ) := by
      intro p hp s hs _ _ hd
      obtain ⟨hpT, hpQ⟩ := Finset.mem_sdiff.mp hp
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · have heq := huniq 5 h5 p hpT 19 h19 hd (by decide)
        exact absurd (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 19)) hpQ
      · simp
    have hrem : ∑ p ∈ T \ Q, (p + 1).factorization 3 ≤ 3 := by
      have hs := Finset.sum_sdiff (f := fun p => (p + 1).factorization 3) hQsub
      have hQval : ∑ p ∈ Q, (p + 1).factorization 3 = 1 := by
        simp only [Q, Finset.sum_insert (by decide : (5 : ℕ) ∉ ({19} : Finset ℕ)), Finset.sum_singleton]
        have h5v : (5 + 1 : ℕ).factorization 3 = 1 := by
          have : (5 + 1 : ℕ) = 2 * 3 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.prime_three.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
        have h19v : (19 + 1 : ℕ).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 20)
        omega
      omega
    have hrat : (∏ q ∈ Q, ab q) = (24 : ℚ) / 19 := by
      simp only [Q, Finset.prod_insert (by decide : (5 : ℕ) ∉ ({19} : Finset ℕ)), Finset.prod_singleton, ab]
      norm_num
    have hfit : Fits T Q ⟨19, [19], 3, 24, 19⟩ :=
      ⟨⟨hQsub, by simp [Q], hcut, havail, hrem⟩, by decide, hrat⟩
    have hlo : ((81 * 2 ^ 50 - 64 : ℕ) : ℚ) / ((64 * 2 ^ 50 : ℕ) : ℚ) ≤ ∏ p ∈ T, ab p := by
      have h1 : ((81 * 2 ^ 50 - 64 : ℕ) : ℚ) / ((64 * 2 ^ 50 : ℕ) : ℚ) = (81 : ℚ) / 64 - 1 / (2 : ℚ) ^ 50 := by
        norm_num
      rw [h1]; exact hwin.1
    have hhi : (∏ p ∈ T, ab p) ≤ ((81 * 2 ^ 50 + 64 : ℕ) : ℚ) / ((64 * 2 ^ 50 : ℕ) : ℚ) := by
      have h1 : ((81 * 2 ^ 50 + 64 : ℕ) : ℚ) / ((64 * 2 ^ 50 : ℕ) : ℚ) = (81 : ℚ) / 64 + 1 / (2 : ℚ) ^ 50 := by
        norm_num
      rw [h1]; exact hwin.2
    exact walk_sound (hgraph forb3 hav) (by positivity) hlo hhi 12 _ Q hfit checkW3

end OMA.P_Erdos1052_R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 :=
  OMA.P_Erdos1052_R2H2R1H1.step
