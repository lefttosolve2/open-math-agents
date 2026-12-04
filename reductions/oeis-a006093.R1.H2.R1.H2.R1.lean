import OMAReductions.R_oeis_a006093_R1_H2_R1

/-!
A prime dividing the shift cannot divide any selected denominator. If
all denominator powers equal one modulo n, clearing denominators counts
one term per index modulo n. For shifts divisible by six and even
exponents, this forces the lengths to differ by a multiple of 24.
-/
open Finset OMA.S_oeis_a006093
open scoped BigOperators

namespace OMA.R_oeis_a006093_R1_H2_R1_H2_R1

private abbrev pp (k : ℕ) := Nat.nth Nat.Prime (k-1)

private lemma avoids_shift {d i j s t q : ℕ} (hi : 0<i) (hij : i≤j) (hjs : j<s)
    (hq : q.Prime) (qd : q∣d)
    (support : ∀ k ∈ Icc i j ∪ Icc s t, pp k+d ∣ ((Icc i j ∪ Icc s t).erase k).lcm
      (fun l => pp l-pp k+(pp k-pp l))) :
    ∀ k ∈ Icc i j ∪ Icc s t, ¬ q ∣ pp k+d := by
  classical
  let U := Icc i j ∪ Icc s t
  have pos {r : ℕ} (hr : r ∈ U) : 0<r := by
    rcases mem_union.mp hr with h | h
    · have := (mem_Icc.mp h).1; omega
    · have := (mem_Icc.mp h).1; omega
  intro k hk hd
  have qpk : q ∣ pp k := by simpa using Nat.dvd_sub hd qd
  have pk : q = pp k := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime _)).mp qpk
  let f := fun l => pp l-pp k+(pp k-pp l)
  have prod : q ∣ ∏ l ∈ U.erase k, f l :=
    (hd.trans (support k hk)).trans (Finset.lcm_dvd fun l hl => dvd_prod_of_mem f hl)
  obtain ⟨l,hl,hgap⟩ := hq.prime.dvd_finset_prod_iff _ |>.mp prod
  have qpl : q ∣ pp l := by
    by_cases h : pp k ≤ pp l
    · have hdiff : q ∣ pp l-pp k := by simpa [f,Nat.sub_eq_zero_of_le h] using hgap
      simpa [Nat.sub_add_cancel h] using dvd_add hdiff qpk
    · have hle : pp l ≤ pp k := by omega
      have hdiff : q ∣ pp k-pp l := by simpa [f,Nat.sub_eq_zero_of_le hle] using hgap
      have restore : pp k-(pp k-pp l)=pp l := by omega
      simpa only [restore] using Nat.dvd_sub qpk hdiff
  have pl : q = pp l := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime _)).mp qpl
  have idx : l-1=k-1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (pl.symm.trans pk)
  have hlpos := pos (mem_of_mem_erase hl)
  have hkpos := pos hk
  exact (mem_erase.mp hl).1 (by omega)

private lemma length_mod {A B : Finset ℕ} {a : ℕ → ℕ} {m n : ℕ}
    (pos : ∀ k, 0<a k)
    (eq : (∑ k ∈ A, (1:ℚ)/(a k:ℚ)^m) = ∑ k ∈ B, (1:ℚ)/(a k:ℚ)^m)
    (units : ∀ k ∈ A∪B, (a k)^m ≡ 1 [MOD n]) :
    A.card ≡ B.card [MOD n] := by
  classical
  let U := A ∪ B
  have clear (S : Finset ℕ) (sub : S ⊆ U) :
      (∏ k ∈ U, (a k:ℚ)^m) * (∑ k ∈ S, (1:ℚ)/(a k:ℚ)^m) =
        ((∑ k ∈ S, ∏ r ∈ U.erase k, (a r)^m : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    have ne : (a k:ℚ)≠0 := by exact_mod_cast (pos k).ne'
    rw [← Finset.prod_erase_mul U (fun r => (a r:ℚ)^m) (sub hk), mul_assoc,
      mul_one_div_cancel (pow_ne_zero _ ne), mul_one]
  have en : (∑ k ∈ A, ∏ r ∈ U.erase k, (a r)^m) = ∑ k ∈ B, ∏ r ∈ U.erase k, (a r)^m := by
    have left := clear A (fun k hk => mem_union_left _ hk)
    have right := clear B (fun k hk => mem_union_right _ hk)
    rw [eq,right] at left
    exact_mod_cast left.symm
  have ez := congrArg (fun c : ℕ => (c:ZMod n)) en
  push_cast at ez
  have mass (S : Finset ℕ) :
      (∑ k ∈ S, ∏ r ∈ U.erase k, (a r:ZMod n)^m) = (S.card:ZMod n) := by
    calc
      _ = ∑ _ ∈ S, (1:ZMod n) := by
        apply sum_congr rfl
        intro k _
        apply prod_eq_one
        intro r hr
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (units r (mem_of_mem_erase hr))
      _ = _ := by simp
  rw [mass A,mass B] at ez
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp ez

private lemma square_unit24 {a : ℕ} (h2 : ¬2∣a) (h3 : ¬3∣a) : a^2 ≡ 1 [MOD 24] := by
  have small : ∀ z : Fin 24, z.val%2 ≠ 0 → z.val%3 ≠ 0 → z.val^2%24=1 := by decide
  let z : Fin 24 := ⟨a%24,Nat.mod_lt _ (by decide)⟩
  have two : z.val%2 = a%2 := Nat.mod_mod_of_dvd a (by decide)
  have three : z.val%3 = a%3 := Nat.mod_mod_of_dvd a (by decide)
  change a^2%24 = 1%24
  rw [Nat.pow_mod a]
  exact small z (fun h => h2 (Nat.dvd_of_mod_eq_zero (two.symm.trans h)))
    (fun h => h3 (Nat.dvd_of_mod_eq_zero (three.symm.trans h)))

def H1 : Prop :=
  let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
  ∀ d m i j s t : ℕ, 0 < d → 1 < m → 0 < i → i ≤ j → j < s → s ≤ t →
    j - i < t - s → m * (p s - p i) ≤ (t - s) * (p i + d) →
    (∀ k ∈ Icc i j ∪ Icc s t, p k + d ∣ ((Icc i j ∪ Icc s t).erase k).lcm
      (fun l => p l - p k + (p k - p l))) →
    2∣m →
    (∀ q : ℕ, q.Prime → q∣d → ∀ k ∈ Icc i j ∪ Icc s t, ¬q∣p k+d) →
    (∀ n : ℕ, (∀ k ∈ Icc i j ∪ Icc s t, (p k+d)^m ≡ 1 [MOD n]) → n ∣ (t-s)-(j-i)) →
    (6∣d → 24∣(t-s)-(j-i)) →
    intervalSum d m i j ≠ intervalSum d m s t

def H2 : Prop :=
  let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
  ∀ d m i j s t : ℕ, 0 < d → 1 < m → 0 < i → i ≤ j → j < s → s ≤ t →
    j - i < t - s → m * (p s - p i) ≤ (t - s) * (p i + d) →
    (∀ k ∈ Icc i j ∪ Icc s t, p k + d ∣ ((Icc i j ∪ Icc s t).erase k).lcm
      (fun l => p l - p k + (p k - p l))) →
    (¬2∣m) →
    (∀ q : ℕ, q.Prime → q∣d → ∀ k ∈ Icc i j ∪ Icc s t, ¬q∣p k+d) →
    (∀ n : ℕ, (∀ k ∈ Icc i j ∪ Icc s t, (p k+d)^m ≡ 1 [MOD n]) → n ∣ (t-s)-(j-i)) →
    intervalSum d m i j ≠ intervalSum d m s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R1_H2_R1.H2 := by
  intro even_case odd_case p d m i j s t hd hm hi hij hjs hst longer size support eq
  have excludes := fun q (hq : q.Prime) (qd : q∣d) => avoids_shift hi hij hjs hq qd support
  have em : (∑ k ∈ Icc i j, (1:ℚ)/((p k+d:ℕ):ℚ)^m) =
      ∑ k ∈ Icc s t, (1:ℚ)/((p k+d:ℕ):ℚ)^m := by
    simpa [intervalSum,p] using eq
  have length_test (n : ℕ) (units : ∀ k ∈ Icc i j ∪ Icc s t, (p k+d)^m ≡ 1 [MOD n]) :
      n ∣ (t-s)-(j-i) := by
    have ec := length_mod (a:=fun k => p k+d) (fun k => by omega) em units
    simp only [Nat.card_Icc] at ec
    have diff : (t+1-s)-(j+1-i) = (t-s)-(j-i) := by omega
    rw [← diff]
    exact ec.dvd'
  by_cases two : 2∣m
  · have test24 (six : 6∣d) : 24∣(t-s)-(j-i) := by
      apply length_test
      intro k hk
      have q2 := excludes 2 (by decide) ((show 2∣6 by decide).trans six) k hk
      have q3 := excludes 3 (by decide) ((show 3∣6 by decide).trans six) k hk
      obtain ⟨v,hv⟩ := two
      rw [hv,pow_mul]
      simpa using (square_unit24 q2 q3).pow v
    exact even_case d m i j s t hd hm hi hij hjs hst longer size support two excludes length_test test24 eq
  · exact odd_case d m i j s t hd hm hi hij hjs hst longer size support two excludes length_test eq

end OMA.R_oeis_a006093_R1_H2_R1_H2_R1
