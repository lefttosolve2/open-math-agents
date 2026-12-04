import OMAReductions.R_oeis_a260080_R1
import Mathlib
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-! Prime ranks at which 2 is a square. Credit: @ordinarybob. The analytic input is Daniel Shiu, Strings of Congruent Primes, JLMS 61 (2000), 359–373, https://doi.org/10.1112/S0024610799007863. The checked deduction applies even to arbitrary residue classes of ranks. No unproved upstream declaration is invoked. -/
/-! Rank selection and the supplementary law for quadratic residues of 2. -/
namespace OMA.ShiuRanks
open Finset

theorem root_iff (q : ℕ) (prime : q.Prime) (gt : 2 < q) :
    (∃ a : ℕ, a < q ∧ a^2%q=2) ↔ q%8=1 ∨ q%8=7 := by
  letI : Fact q.Prime := ⟨prime⟩
  have hf : IsSquare (2:ZMod q) ↔ q%8 ≠ 3 ∧ q%8 ≠ 5 := by
    simpa using (FiniteField.isSquare_two_iff (F:=ZMod q))
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have rem := Nat.mod_lt q (by decide : 0 < 8)
  have parity : q%8%2=q%2 := Nat.mod_mod_of_dvd q (by decide : 2 ∣ 8)
  constructor
  · rintro ⟨a,_,eq⟩
    have zm : ((a:ZMod q)^2)=(2:ZMod q) := by
      have modEq : a^2 ≡ 2 [MOD q] := by
        change a^2%q=2%q; rw [Nat.mod_eq_of_lt gt]; exact eq
      simpa using (ZMod.natCast_eq_natCast_iff (a^2) 2 q).mpr modEq
    have conditions := hf.mp ⟨(a:ZMod q),by simpa [sq] using zm.symm⟩
    omega
  · intro good
    obtain ⟨z,hz⟩ := hf.mpr (by omega)
    have eq : ((z.val^2:ℕ):ZMod q)=((2:ℕ):ZMod q) := by
      rw [sq,Nat.cast_mul,ZMod.natCast_zmod_val]; exact hz.symm
    have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    change z.val^2%q=2%q at modEq
    exact ⟨z.val,ZMod.val_lt z,Eq.trans modEq (Nat.mod_eq_of_lt gt)⟩

theorem ranked_multiple (m n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, 0 < i ∧ m ≤ i*n-1 ∧ i*n-1 < m+n := by
  let i := m/n+1
  have division := Nat.mod_add_div m n
  have small := Nat.mod_lt m hn
  have eq : i*n=n*(m/n)+n := by dsimp [i]; ring
  exact ⟨i,Nat.zero_lt_succ _,by omega,by omega⟩

theorem arbitrary_rank_class (m n r : ℕ) (hn : 0 < n) (hr : r < n) :
    ∃ t : ℕ, m ≤ t ∧ t < m+n ∧ (t+1)%n=r := by
  let j := (r+n-((m+1)%n))%n
  have rem := Nat.mod_lt (m+1) hn
  refine ⟨m+j,by omega,by have h := Nat.mod_lt (r+n-((m+1)%n)) hn; dsimp [j]; omega,?_⟩
  have step : (m+1)%n+(r+n-(m+1)%n)=r+n := by omega
  have eq : (m+j+1)%n=((m+1)%n+(r+n-((m+1)%n)))%n := by
    dsimp [j]
    rw [show m+(r+n-(m+1)%n)%n+1=(m+1)+(r+n-(m+1)%n)%n by omega]
    simp [Nat.add_mod]
  rw [eq,step,Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem shiu_specialization_gives_all_classes
    (strings : ∀ n : ℕ, 0 < n →
      {m : ℕ | ∀ q ∈ (Finset.Ico m (m+n)).image (Nat.nth Nat.Prime), q ≡ 1 [MOD 8]}.Infinite)
    (n r B : ℕ) (hn : 0 < n) (hr : r < n) :
    ∃ t > B, (t+1)%n=r ∧ let q := Nat.nth Nat.Prime t
      2 < q ∧ ∃ a : ℕ, a < q ∧ a^2%q=2 := by
  obtain ⟨m,block,above⟩ := Set.infinite_iff_exists_gt.mp (strings n hn) B
  obtain ⟨t,low,high,cl⟩ := arbitrary_rank_class m n r hn hr
  let q := Nat.nth Nat.Prime t
  have pp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have res := block q (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨low,high⟩))
  change q%8=1 at res
  have gt : 2 < q := by have h := pp.two_le; omega
  exact ⟨t,by omega,cl,gt,(root_iff q pp gt).mpr (Or.inl res)⟩

theorem unbounded_ranks_without_shiu (B : ℕ) :
    ∃ r > B, let q := Nat.nth Nat.Prime (r-1)
      2 < q ∧ ∃ a : ℕ, a < q ∧ a^2%q=2 := by
  obtain ⟨q,above,pp,con⟩ := Nat.forall_exists_prime_gt_and_modEq (Nat.nth Nat.Prime B)
    (q:=8) (a:=1) (by decide) (by decide)
  let t := Nat.count Nat.Prime q
  have nth : Nat.nth Nat.Prime t=q := Nat.nth_count pp
  have cmp : Nat.nth Nat.Prime B < Nat.nth Nat.Prime t := nth ▸ above
  have bt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp cmp
  have res : q%8=1 := con
  have gt : 2 < q := by have h := pp.two_le; omega
  refine ⟨t+1,by omega,?_⟩
  simp only [Nat.add_sub_cancel,nth]
  exact ⟨gt,(root_iff q pp gt).mpr (Or.inl res)⟩
end OMA.ShiuRanks

namespace OMA.ShiuRanks
set_option maxRecDepth 8000 in
private theorem prime_at_24 : Nat.nth Nat.Prime (24-1)=89 := Nat.nth_count (by norm_num1 : (89:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_30 : Nat.nth Nat.Prime (30-1)=113 := Nat.nth_count (by norm_num1 : (113:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_21 : Nat.nth Nat.Prime (21-1)=73 := Nat.nth_count (by norm_num1 : (73:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_22 : Nat.nth Nat.Prime (22-1)=79 := Nat.nth_count (by norm_num1 : (79:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_27 : Nat.nth Nat.Prime (27-1)=103 := Nat.nth_count (by norm_num1 : (103:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_52 : Nat.nth Nat.Prime (52-1)=239 := Nat.nth_count (by norm_num1 : (239:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_56 : Nat.nth Nat.Prime (56-1)=263 := Nat.nth_count (by norm_num1 : (263:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_64 : Nat.nth Nat.Prime (64-1)=311 := Nat.nth_count (by norm_num1 : (311:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_20 : Nat.nth Nat.Prime (20-1)=71 := Nat.nth_count (by norm_num1 : (71:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_25 : Nat.nth Nat.Prime (25-1)=97 := Nat.nth_count (by norm_num1 : (97:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_31 : Nat.nth Nat.Prime (31-1)=127 := Nat.nth_count (by norm_num1 : (127:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_36 : Nat.nth Nat.Prime (36-1)=151 := Nat.nth_count (by norm_num1 : (151:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_46 : Nat.nth Nat.Prime (46-1)=199 := Nat.nth_count (by norm_num1 : (199:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_51 : Nat.nth Nat.Prime (51-1)=233 := Nat.nth_count (by norm_num1 : (233:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_58 : Nat.nth Nat.Prime (58-1)=271 := Nat.nth_count (by norm_num1 : (271:ℕ).Prime)
set_option maxRecDepth 8000 in
private theorem prime_at_76 : Nat.nth Nat.Prime (76-1)=383 := Nat.nth_count (by norm_num1 : (383:ℕ).Prime)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem checked_through_32 (n : ℕ) (hn : 1 ≤ n) (small : n ≤ 32) :
    ∃ i : ℕ, 0 < i ∧ let q := Nat.nth Nat.Prime (i*n-1)
      2 < q ∧ ∃ a : ℕ, a < q ∧ a^2%q=2 := by
  let S : Finset ℕ := {24,30,21,22,27,52,56,64,20,25,31,36,46,51,58,76}
  have cover : ∀ z : Fin 33, 0 < z.val → (S.filter (fun r => r%z.val=0)).Nonempty := by
    decide +kernel
  obtain ⟨r,mem⟩ := cover ⟨n,by omega⟩ hn
  obtain ⟨inside,mod0⟩ := Finset.mem_filter.mp mem
  have cert (r : ℕ) (h : r ∈ S) : 0 < r ∧ 2 < Nat.nth Nat.Prime (r-1) ∧
      ((Nat.nth Nat.Prime (r-1))%8=1 ∨ (Nat.nth Nat.Prime (r-1))%8=7) := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [prime_at_24]; decide
    · rw [prime_at_30]; decide
    · rw [prime_at_21]; decide
    · rw [prime_at_22]; decide
    · rw [prime_at_27]; decide
    · rw [prime_at_52]; decide
    · rw [prime_at_56]; decide
    · rw [prime_at_64]; decide
    · rw [prime_at_20]; decide
    · rw [prime_at_25]; decide
    · rw [prime_at_31]; decide
    · rw [prime_at_36]; decide
    · rw [prime_at_46]; decide
    · rw [prime_at_51]; decide
    · rw [prime_at_58]; decide
    · rw [prime_at_76]; decide
  obtain ⟨pos,gt,res⟩ := cert r inside
  obtain ⟨i,eq⟩ := Nat.dvd_of_mod_eq_zero mod0
  have ip : 0 < i := by by_contra! bad; simp [show i=0 by omega] at eq; omega
  refine ⟨i,ip,?_⟩
  rw [mul_comm i n,←eq]
  exact ⟨gt,(root_iff _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) gt).mpr res⟩
end OMA.ShiuRanks


namespace OMA.R_oeis_a260080_R1_H1_R1
open OMA.S_oeis_a260080

/-- These ranks are discharged below from explicit prime ranks. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 32 → ∃ i : ℕ, 0 < i ∧
    let q := prime (i*n)
    2 < q ∧ ∃ a : ℕ, a < q ∧ a^2%q=2

/-- This is required only for n>32, modulus 8, and the reduced residue 1.
It is a special case of Daniel Shiu, Strings of Congruent Primes (2000). -/
def H2 : Prop :=
  ∀ n : ℕ, 32 < n → ∃ m : ℕ,
    ∀ q ∈ (Finset.Ico m (m+n)).image (Nat.nth Nat.Prime), q ≡ 1 [MOD 8]

theorem finite_case : H1 := fun n hn small => OMA.ShiuRanks.checked_through_32 n hn small

theorem main : H1 → H2 → OMA.R_oeis_a260080_R1.H1 := by
  intro finite shiu n hn
  by_cases early : n ≤ 32
  · exact finite n hn early
  · obtain ⟨m,block⟩ := shiu n (by omega)
    obtain ⟨i,positive,lo,hi⟩ := OMA.ShiuRanks.ranked_multiple m n hn
    let q := prime (i*n)
    have pp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have one := block q (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨lo,hi⟩))
    change q%8=1 at one
    have gt : 2 < q := by have p2 := pp.two_le; omega
    exact ⟨i,positive,gt,(OMA.ShiuRanks.root_iff q pp gt).mpr (Or.inl one)⟩
end OMA.R_oeis_a260080_R1_H1_R1
