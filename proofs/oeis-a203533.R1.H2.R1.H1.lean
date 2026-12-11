import OMAReductions.R_oeis_a203533_R1_H2_R1

open Finset

namespace CompositePairs

/-- Unordered pairs of distinct elements whose sum is divisible by `q`. -/
def pairs (q : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ j ∈ A, #((A.filter fun i => i < j ∧ q ∣ i + j))

/-- Every translate of a block of length `q * L` contains `L` multiples of `q`. -/
theorem card_filter_dvd_add_full {q : ℕ} (hq : 0 < q) (L j : ℕ) :
    #((Icc 1 (q * L)).filter fun i => q ∣ i + j) = L := by
  let s := (Ioc 0 j).filter (q ∣ ·)
  let t := (Ioc 0 (q * L + j)).filter (q ∣ ·)
  have hst : s ⊆ t := by
    intro x hx
    simp only [s, t, mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have hcard : #((Icc 1 (q * L)).filter fun i => q ∣ i + j) = #(t \ s) := by
    refine card_bij (fun i _ => i + j) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_Icc] at hi
      simp only [t, s, mem_sdiff, mem_filter, mem_Ioc]
      exact ⟨⟨⟨by omega, by omega⟩, hi.2⟩, by omega⟩
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
    · intro x hx
      simp only [t, s, mem_sdiff, mem_filter, mem_Ioc] at hx
      have hjx : j < x := by
        by_contra! hxj
        exact hx.2 ⟨⟨hx.1.1.1, hxj⟩, hx.1.2⟩
      refine ⟨x - j, ?_, Nat.sub_add_cancel hjx.le⟩
      simp only [mem_filter, mem_Icc, Nat.sub_add_cancel hjx.le]
      exact ⟨⟨by omega, by omega⟩, hx.1.2⟩
  have hdiff := card_sdiff_add_card_eq_card hst
  change #(t \ s) + #((Ioc 0 j).filter (q ∣ ·)) =
    #((Ioc 0 (q * L + j)).filter (q ∣ ·)) at hdiff
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.mul_add_div hq] at hdiff
  omega

private def orderedPairs (q : ℕ) (A B : Finset ℕ) : ℕ :=
  ∑ j ∈ B, ∑ i ∈ A, if q ∣ i + j then 1 else 0

private theorem orderedPairs_full_left {q : ℕ} (hq : 0 < q) (L : ℕ) (C : Finset ℕ) :
    orderedPairs q (Icc 1 (q * L)) C = L * C.card := by
  unfold orderedPairs
  simp_rw [← card_filter, card_filter_dvd_add_full hq L]
  simp [Nat.mul_comm]

private theorem orderedPairs_self {q : ℕ} (hq : Odd q) (A : Finset ℕ) :
    orderedPairs q A A = 2 * pairs q A + #(A.filter (q ∣ ·)) := by
  let lower (i j : ℕ) : ℕ := if i < j ∧ q ∣ i + j then 1 else 0
  let diagonal (i j : ℕ) : ℕ := if i = j then (if q ∣ j then 1 else 0) else 0
  have hsplit (i j : ℕ) : (if q ∣ i + j then 1 else 0 : ℕ) =
      (lower i j + lower j i) + diagonal i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [lower, diagonal, hij, hij.ne, not_lt_of_ge hij.le]
    · have hdvd : q ∣ i + i ↔ q ∣ i := by
        rw [← two_mul]
        exact ⟨(Nat.coprime_two_right.mpr hq).dvd_of_dvd_mul_left,
          fun h => dvd_mul_of_dvd_right h 2⟩
      simp [lower, diagonal, hdvd]
    · simp [lower, diagonal, hji, hji.ne.symm, not_lt_of_ge hji.le, Nat.add_comm j i]
  have hswap : (∑ j ∈ A, ∑ i ∈ A, lower j i) = ∑ j ∈ A, ∑ i ∈ A, lower i j :=
    sum_comm
  have hlower : (∑ j ∈ A, ∑ i ∈ A, lower i j) = pairs q A := by
    simp only [pairs, lower, card_filter]
  have hdiag : (∑ j ∈ A, ∑ i ∈ A, diagonal i j) = #(A.filter (q ∣ ·)) := by
    rw [card_filter]
    exact sum_congr rfl fun j hj => by simp [diagonal, hj]
  unfold orderedPairs
  simp_rw [hsplit, sum_add_distrib]
  rw [hswap, hlower, hdiag]
  omega

/-- Twice the unordered pair count of a full block, plus its diagonal count. -/
theorem pairs_full {q : ℕ} (hq : Odd q) (L : ℕ) :
    2 * pairs q (Icc 1 (q * L)) + L = q * L ^ 2 := by
  let U := Icc 1 (q * L)
  have hcard : U.card = q * L := by simp [U, Nat.card_Icc]
  have hdiag : #(U.filter (q ∣ ·)) = L := by
    simpa [U] using card_filter_dvd_add_full hq.pos L 0
  have h := orderedPairs_self hq U
  rw [orderedPairs_full_left hq.pos L U, hcard, hdiag] at h
  unfold U at h
  rw [← h]
  ring

end CompositePairs

/-! Reflection identities for the index-pair baseline. -/
namespace CompositePairs
open Finset

def base (q n : ℕ) : ℕ := ∑ i ∈ range n, i / q

private theorem floor_reflect {q L i : ℕ} (hq : 0 < q) (hi : i < q*L) :
    (q*L-1-i)/q + i/q + 1 = L := by
  have ha : i/q < L := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hi)
  have hb : L - (i/q + 1) + (i/q + 1) = L := by omega
  have hmul := congrArg (fun t => t*q) hb
  rw [Nat.add_mul,Nat.add_mul] at hmul
  have hr := Nat.mod_lt i hq
  have he := Nat.div_add_mod i q
  have hs : q*L - 1 - i + i + 1 = q*L := by omega
  have hdiv : (q*L-1-i)/q = L-(i/q+1) := by
    rw [Nat.mul_comm q (i/q)] at he
    rw [Nat.one_mul,Nat.mul_comm L q] at hmul
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul]; omega
  omega

theorem base_complement (q L a b : ℕ) (hq : 0 < q) (hab : a+b=q*L) :
    (base q a : ℤ) = base q (q*L) - (L:ℤ)*b + b + base q b := by
  have ht : (∑ i ∈ range b, ((a+i)/q + (b-1-i)/q + 1)) = b*L := by
    convert sum_const_nat (s:=range b) (m:=L) ?_ using 1 <;> try simp
    intro i hi
    have h := floor_reflect (q:=q) (L:=L) (i:=a+i) hq (by omega)
    have he : q*L-1-(a+i) = b-1-i := by omega
    rw [he] at h
    omega
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at ht
  rw [sum_range_reflect (fun i => i/q) b] at ht
  have hf : base q (q*L) = base q a + ∑ i ∈ range b, (a+i)/q := by
    simp only [base,←hab,sum_range_add]
  change (∑ i ∈ range b, (a+i)/q) + base q b + b = b*L at ht
  rw [mul_comm] at ht
  omega

theorem base_full (q L : ℕ) (hq : 0<q) : 2*base q (q*L) + q*L = q*L*L := by
  have h := base_complement q L 0 (q*L) hq (by simp)
  simp only [base,range_zero,sum_empty,Nat.cast_zero] at h
  exact_mod_cast (show (2:ℤ)*(∑ i ∈ range (q*L), i/q : ℕ) + (q*L:ℕ) = (q*L:ℕ)*L by linarith)

end CompositePairs

/-! The first `n` composite values as a finite set. -/
namespace CompositePairs
open OMA.S_oeis_a203533 Finset

private theorem inf_composite : (Set.ofPred (fun m : ℕ => 1 < m ∧ ¬ m.Prime)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨2*(a+2), ⟨by omega, Nat.not_prime_mul (by decide) (by omega)⟩,by omega⟩

theorem c_lt_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : c i < c j ↔ i < j := by
  rw [c,c,Nat.nth_lt_nth inf_composite]; omega

theorem c_prop (i : ℕ) : 1 < c i ∧ ¬(c i).Prime := Nat.nth_mem_of_infinite inf_composite _

noncomputable def first (n : ℕ) := (Icc 1 n).image c

private theorem inj_Icc (n : ℕ) : Set.InjOn c (Icc 1 n : Finset ℕ) := by
  intro i hi j hj he
  have h₁ := (mem_Icc.mp hi).1; have h₂ := (mem_Icc.mp hj).1
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (ne_of_lt ((c_lt_iff h₁ h₂).mpr h) he)
  · exact h
  · exact False.elim (ne_of_lt ((c_lt_iff h₂ h₁).mpr h) he.symm)

theorem mem_first {n x : ℕ} (hn : 1≤n) : x ∈ first n ↔ 1<x ∧ ¬ x.Prime ∧ x ≤ c n := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hin⟩ := mem_Icc.mp hi
    exact ⟨(c_prop i).1,(c_prop i).2,not_lt.mp fun h => hin.not_gt ((c_lt_iff hn hi).mp h)⟩
  · rintro ⟨hx,hp,hle⟩
    let j := Nat.count (fun m : ℕ => 1 < m ∧ ¬ m.Prime) x + 1
    have hj : 1≤j := Nat.le_add_left ..
    have he : c j = x := by simpa [c,j] using Nat.nth_count (p:=fun m : ℕ => 1 < m ∧ ¬ m.Prime) (show 1 < x ∧ ¬ x.Prime from ⟨hx,hp⟩)
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,not_lt.mp fun h => hle.not_gt (he ▸ (c_lt_iff hn hj).mpr h)⟩,he⟩

theorem reindex (q n : ℕ) :
    (∑ y ∈ first n, #((first n).filter fun x => x<y ∧ q ∣ x+y)) =
    ∑ j ∈ Icc 1 n, #((Ico 1 j).filter fun i => q ∣ c i+c j) := by
  classical
  unfold first
  rw [sum_image (inj_Icc n)]
  apply sum_congr rfl
  intro j hj
  have he : (((Icc 1 n).image c).filter fun x => x<c j ∧ q ∣ x+c j) =
      (((Ico 1 j).filter fun i => q ∣ c i+c j).image c) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hi,hlt,hd⟩ := mem_filter.mp hx
      obtain ⟨i,his,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp his).1,(c_lt_iff (mem_Icc.mp his).1 (mem_Icc.mp hj).1).mp hlt⟩,hd⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      obtain ⟨hi,hij⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,hij.le.trans (mem_Icc.mp hj).2⟩,rfl⟩,(c_lt_iff hi (mem_Icc.mp hj).1).mpr hij,hd⟩
  rw [he,card_image_of_injOn]
  exact (inj_Icc n).mono fun i hi => by
    obtain ⟨hi,_⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le.trans (mem_Icc.mp hj).2⟩

end CompositePairs

namespace CompositePairs
open Finset

theorem interval_surplus (q n : ℕ) (hq : Odd q) :
    2 * base q n + (n / q) * (q - 1) ≤ 2 * pairs q (Icc 1 n) := by
  let L := n / q
  let U := Icc 1 (q * L)
  let V := Icc 1 n
  have hprefix : q * L ≤ n := Nat.mul_div_le n q
  have hnext : n < q * (L + 1) := by
    rw [Nat.mul_comm q]
    exact (Nat.div_lt_iff_lt_mul hq.pos).mp (Nat.lt_succ_self L)
  have hbase : base q n = base q (q * L) + (n - q * L) * L := by
    have hs : q * L + (n - q * L) = n := Nat.add_sub_of_le hprefix
    calc
      base q n = base q (q * L) + ∑ i ∈ range (n - q * L), (q * L + i) / q := by
        simp only [base, ← sum_range_add, hs]
      _ = base q (q * L) + ∑ _i ∈ range (n - q * L), L := by
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.mul_add_div hq.pos, Nat.div_eq_of_lt ?_, Nat.add_zero]
        rw [Nat.mul_add, Nat.mul_one] at hnext
        have hi' := mem_range.mp hi
        omega
      _ = _ := by simp
  have hUV : U ⊆ V := by
    intro j hj
    have ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨hj₁, hj₂.trans hprefix⟩
  have hcard : #(V \ U) = n - q * L := by
    have hc := card_sdiff_add_card_eq_card hUV
    have hU : U.card = q * L := by simp [U, Nat.card_Icc]
    have hV : V.card = n := by simp [V, Nat.card_Icc]
    rw [hU, hV] at hc
    omega
  have hrow (j : ℕ) (hj : j ∈ V \ U) : L ≤ #(V.filter fun i => i < j ∧ q ∣ i + j) := by
    have ⟨hjV, hjU⟩ := mem_sdiff.mp hj
    have hjlt : q * L < j := by
      apply Nat.lt_of_not_ge
      exact fun h => hjU (mem_Icc.mpr ⟨(mem_Icc.mp hjV).1, h⟩)
    rw [← card_filter_dvd_add_full hq.pos L j]
    apply card_le_card
    intro i hi
    have ⟨hiU, hdvd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hUV hiU, (mem_Icc.mp hiU).2.trans_lt hjlt, hdvd⟩
  have hpairs : pairs q U + (n - q * L) * L ≤ pairs q V := by
    calc
      _ = pairs q U + ∑ _j ∈ V \ U, L := by simp [hcard]
      _ ≤ (∑ j ∈ U, #(V.filter fun i => i < j ∧ q ∣ i + j)) +
          ∑ j ∈ V \ U, #(V.filter fun i => i < j ∧ q ∣ i + j) := by
        exact add_le_add (sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hUV))
          (sum_le_sum hrow)
      _ = pairs q V := by rw [add_comm, sum_sdiff hUV, pairs]
  have hfull : 2 * base q (q * L) + L * (q - 1) = 2 * pairs q U := by
    have hb := base_full q L hq.pos
    have hp := pairs_full hq L
    have hmul : L * (q - 1) + L = q * L := by
      calc
        _ = L * ((q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [Nat.sub_add_cancel hq.pos, Nat.mul_comm]
    have he : q * L ^ 2 = q * L * L := by ring
    rw [he] at hp
    change _ = 2 * pairs q (Icc 1 (q * L))
    omega
  change 2 * base q n + L * (q - 1) ≤ 2 * pairs q V
  rw [hbase]
  omega

end CompositePairs

open Finset

namespace CompositePairs

theorem pairs_mono {q : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    pairs q A ≤ pairs q B := by
  unfold pairs
  exact (sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hAB)).trans
    (sum_le_sum_of_subset hAB)

theorem deletion_cost {q n : ℕ} (hq : 0 < q) (A : Finset ℕ) (hA : A ⊆ Icc 1 n) :
    pairs q (Icc 1 n) ≤ pairs q A + (n / q + 1) * ((Icc 1 n) \ A).card := by
  let U := Icc 1 n
  let B := U \ A
  let L := n / q + 1
  let w (i j : ℕ) : ℕ := if i < j ∧ q ∣ i + j then 1 else 0
  have hpairs (S : Finset ℕ) : pairs q S = ∑ j ∈ S, ∑ i ∈ S, w i j := by
    simp only [pairs, w, card_filter]
  have hfull : U ⊆ Icc 1 (q * L) := by
    have hn : n < L * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
    intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hlo, hhi.trans (by simpa only [Nat.mul_comm L q] using hn.le)⟩
  have hdegree (j : ℕ) : (∑ i ∈ U, (if q ∣ i + j then 1 else 0 : ℕ)) ≤ L := by
    rw [← card_filter, ← card_filter_dvd_add_full hq L j]
    exact card_le_card (filter_subset_filter _ hfull)
  have hrow (j : ℕ) : (∑ i ∈ U, w i j) + (∑ i ∈ A, w j i) ≤ L := by
    calc
      _ ≤ (∑ i ∈ U, w i j) + (∑ i ∈ U, w j i) :=
        Nat.add_le_add_left (sum_le_sum_of_subset hA) _
      _ = ∑ i ∈ U, (w i j + w j i) := (sum_add_distrib : _).symm
      _ ≤ ∑ i ∈ U, (if q ∣ i + j then 1 else 0 : ℕ) := by
        apply sum_le_sum
        intro i _
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [w, hij, not_lt_of_ge hij.le]
        · simp [w]
        · simp [w, hji, not_lt_of_ge hji.le, Nat.add_comm j i]
      _ ≤ L := hdegree j
  have hsplit : (∑ j ∈ A, ∑ i ∈ U, w i j) =
      (∑ j ∈ B, ∑ i ∈ A, w j i) + pairs q A := by
    calc
      _ = ∑ j ∈ A, ((∑ i ∈ B, w i j) + (∑ i ∈ A, w i j)) :=
        sum_congr rfl fun _ _ => (sum_sdiff hA).symm
      _ = _ := by rw [sum_add_distrib, sum_comm (s := A) (t := B), hpairs A]
  change pairs q U ≤ pairs q A + L * B.card
  calc
    pairs q U = (∑ j ∈ B, ∑ i ∈ U, w i j) + (∑ j ∈ A, ∑ i ∈ U, w i j) := by
      rw [hpairs U, sum_sdiff hA]
    _ = pairs q A + ∑ j ∈ B, ((∑ i ∈ U, w i j) + (∑ i ∈ A, w j i)) := by
      rw [hsplit, sum_add_distrib, ← Nat.add_assoc, Nat.add_comm _ (pairs q A)]
    _ ≤ pairs q A + ∑ _ ∈ B, L := Nat.add_le_add_left (sum_le_sum fun j _ => hrow j) _
    _ = pairs q A + L * B.card := by simp [Nat.mul_comm]

end CompositePairs

/-! A quantitative range in which the composite-pair inequality is unconditional. -/
namespace CompositePairs
open Finset OMA.S_oeis_a203533

private theorem le_composite (n : ℕ) : n ≤ c n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rcases n with _|n
    · exact (c_prop 1).1.le
    · exact lt_of_le_of_lt ih ((c_lt_iff (by omega) (by omega)).mpr (Nat.lt_succ_self _))

private theorem missing_bound {n : ℕ} (hn : 0 < n) :
    ((Icc 1 n) \ ((Icc 1 n) ∩ first n)).card ≤ n.primeCounting+1 := by
  have hs : (Icc 1 n) \ ((Icc 1 n) ∩ first n) ⊆ insert 1 n.primesLE := by
    intro x hx
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    rcases eq_or_ne x 1 with rfl|hne
    · exact mem_insert_self ..
    · apply mem_insert_of_mem
      apply Nat.mem_primesLE.mpr
      refine ⟨h2,?_⟩
      by_contra hp
      exact hout (mem_inter.mpr ⟨hi,(mem_first hn).mpr ⟨by omega,hp,h2.trans (le_composite n)⟩⟩)
  simpa [Nat.primesLE_card_eq_primeCounting] using (card_le_card hs).trans (card_insert_le 1 n.primesLE)

theorem large_modulus (q n : ℕ) (hq : Odd q) (h : 4*(n.primeCounting+1)<q) :
    base q n ≤ pairs q (first n) := by
  by_cases hnq : n < q
  · have hz : base q n = 0 := sum_eq_zero fun i hi => Nat.div_eq_of_lt ((mem_range.mp hi).trans hnq)
    rw [hz]; exact Nat.zero_le _
  have hn : 0 < n := hq.pos.trans_le (by omega)
  let d := n.primeCounting+1
  let L := n/q
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hq.pos).mpr (by simp; omega)
  have he := interval_surplus q n hq
  have hd := deletion_cost hq.pos ((Icc 1 n) ∩ first n) inter_subset_left
  have hm := pairs_mono (q:=q) (A:=(Icc 1 n) ∩ first n) (B:=first n) inter_subset_right
  have hbudget : 2 * ((L+1)*d) ≤ L*(q-1) := calc
    _ ≤ 2*((L+L)*d) := by gcongr
    _ = L*(4*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [d]; omega)
  have hcost := Nat.mul_le_mul_left (L+1) (missing_bound hn)
  change 2*base q n + L*(q-1) ≤ _ at he
  change _ ≤ _ + (L+1)*_ at hd
  change _ ≤ (L+1)*d at hcost
  omega

end CompositePairs

open CompositePairs

theorem OMA.solution : OMA.R_oeis_a203533_R1_H2_R1.H1 := by
  intro q n hq h
  rw [← reindex]
  exact large_modulus q n hq h

