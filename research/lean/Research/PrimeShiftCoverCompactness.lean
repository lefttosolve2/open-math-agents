import Research.SophieGermainPrimeShifts

/-! A bounded number of prime divisors cannot produce a new local obstruction
at each successive cutoff without producing one obstruction for the entire set. -/
namespace PrimeShiftCover

private def Covers (S : Set ℕ) (r : ℕ) (skip : Finset ℕ) : Prop :=
  ∃ a : ℕ, ∃ P : Finset ℕ, P.card ≤ r ∧ (∀ p ∈ P, p.Prime ∧ p ∉ skip) ∧
    ∀ x ∈ S, ∃ p ∈ P, p ∣ a+x

private theorem add_class {S : Set ℕ} {r p b : ℕ} {skip : Finset ℕ}
    (hp : p.Prime) (hskip : p ∉ skip)
    (hc : Covers {x | x ∈ S ∧ ¬p ∣ b+x} r (insert p skip)) : Covers S (r+1) skip := by
  obtain ⟨a,P,hcard,hP,hit⟩ := hc
  have hnew : p ∉ P := fun h => (hP p h).2 (Finset.mem_insert_self _ _)
  let M := ∏ q ∈ P, q
  have cop : M.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
    exact hnew (((Nat.prime_dvd_prime_iff_eq hp (hP q hq).1).mp hd).symm ▸ hq)
  obtain ⟨w,wm,wp⟩ := Nat.chineseRemainder cop a b
  refine ⟨w,insert p P,by simp [hnew,hcard],?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hp,hskip⟩
    · exact ⟨(hP q hq).1,fun he => (hP q hq).2 (Finset.mem_insert_of_mem he)⟩
  · intro x hx
    by_cases h : p ∣ b+x
    · exact ⟨p,Finset.mem_insert_self _ _,((wp.add_right x).dvd_iff (dvd_refl p)).mpr h⟩
    · obtain ⟨q,hq,hd⟩ := hit x ⟨hx,h⟩
      have qm : q ∣ M := Finset.dvd_prod_of_mem (fun z : ℕ => z) hq
      exact ⟨q,Finset.mem_insert_of_mem hq,((wm.add_right x).dvd_iff qm).mpr hd⟩

private theorem finite_obstruction (r : ℕ) (S : Set ℕ) (skip : Finset ℕ)
    (bad : ¬ Covers S r skip) : ∃ F : Finset ℕ, ↑F ⊆ S ∧ ¬ Covers ↑F r skip := by
  classical
  induction r generalizing S skip with
  | zero =>
    have hs : S.Nonempty := by
      by_contra! h
      exact bad ⟨0,∅,by simp,by simp,by simp [h]⟩
    obtain ⟨x,hx⟩ := hs
    refine ⟨{x},by simpa using hx,?_⟩
    rintro ⟨a,P,hc,_,hit⟩
    have hP : P = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨q,hq,_⟩ := hit x (by simp)
    simp [hP] at hq
  | succ r ih =>
    by_cases fin : S.Finite
    · exact ⟨fin.toFinset,by simp,by simpa using bad⟩
    obtain ⟨B,hB,hcard⟩ := (show S.Infinite from fin).exists_subset_card_eq (r+2)
    let M := B.sup id
    let I := (Finset.range (M+1)).product (Finset.range (M+1))
    have branch (z : ℕ × ℕ) : ∃ F : Finset ℕ, ↑F ⊆ S ∧
        (z.1.Prime → z.1 ∉ skip → (∀ x ∈ F, ¬ z.1 ∣ z.2+x) ∧
          ¬ Covers ↑F r (insert z.1 skip)) := by
      by_cases hz : z.1.Prime ∧ z.1 ∉ skip
      · have h := ih {x | x ∈ S ∧ ¬z.1 ∣ z.2+x} (insert z.1 skip)
            (fun h => bad (add_class hz.1 hz.2 h))
        obtain ⟨F,hF,hfail⟩ := h
        exact ⟨F,fun x hx => (hF hx).1,fun _ _ => ⟨fun x hx => (hF hx).2,hfail⟩⟩
      · exact ⟨∅,by simp,fun h1 h2 => (hz ⟨h1,h2⟩).elim⟩
    choose F hS hf using branch
    let T := B ∪ I.biUnion F
    refine ⟨T,?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hB hx
      · obtain ⟨z,_,zx⟩ := Finset.mem_biUnion.mp hx
        exact hS z zx
    · rintro ⟨a,P,hnum,hpr,hcov⟩
      have pick (x : ℕ) : ∃ p : ℕ, x ∈ B → p ∈ P ∧ p ∣ a+x := by
        by_cases hx : x ∈ B
        · obtain ⟨p,hp,hd⟩ := hcov x (Finset.mem_union_left _ hx)
          exact ⟨p,fun _ => ⟨hp,hd⟩⟩
        · exact ⟨0,fun h => (hx h).elim⟩
      choose g hg using pick
      obtain ⟨x,hx,y,hy,hxy,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (show P.card < B.card by omega) (fun n hn => (hg n hn).1)
      let p := g x
      have hp : p ∈ P := (hg x hx).1
      have hprime := (hpr p hp).1
      have eqv : x ≡ y [MOD p] := by
        apply Nat.ModEq.add_left_cancel' a
        exact (Nat.modEq_zero_iff_dvd.mpr (hg x hx).2).trans
          (Nat.modEq_zero_iff_dvd.mpr (he ▸ (hg y hy).2)).symm
      have small : p ≤ M := by
        by_contra! hbig
        have xM : x ≤ M := Finset.le_sup (f:=id) hx
        have yM : y ≤ M := Finset.le_sup (f:=id) hy
        exact hxy (eqv.eq_of_lt_of_lt (by omega) (by omega))
      let z := (p,a%p)
      have hz : z ∈ I := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change p < M+1; omega),
        Finset.mem_range.mpr (by have := Nat.mod_lt a hprime.pos; change a%p < M+1; omega)⟩
      obtain ⟨miss,notcov⟩ := hf z hprime (hpr p hp).2
      apply notcov
      refine ⟨a,P.erase p,by rw [Finset.card_erase_of_mem hp]; omega,?_,?_⟩
      · intro q hq
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
        exact ⟨(hpr q hm).1,by change q ∉ insert p skip; simpa [Finset.mem_insert, hne] using (hpr q hm).2⟩
      · intro u hu
        obtain ⟨q,hq,hd⟩ := hcov u (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨z,hz,hu⟩))
        refine ⟨q,Finset.mem_erase.mpr ⟨?_,hq⟩,hd⟩
        rintro rfl
        exact miss u hu ((((Nat.mod_modEq a p).add_right u).dvd_iff (dvd_refl _)).mpr hd)


/-- Absence of a fixed congruence obstruction is equivalent to a uniform
finite prefix test at each bound on the number of prime factors of the modulus. -/
theorem uniform_cutoffs_iff (s : ℕ → ℕ) :
    (∀ d a : ℕ, 0 < d → ∃ j, (a+s j).Coprime d) ↔
    ∀ r : ℕ, ∃ K : ℕ, ∀ d a : ℕ, 0 < d → d.primeFactors.card ≤ r →
      ∃ j < K, (a+s j).Coprime d := by
  classical
  constructor
  · intro localTest r
    have noCover : ¬ Covers (Set.range s) r ∅ := by
      rintro ⟨a,P,_,hP,cov⟩
      let d := ∏ p ∈ P, p
      have hd : 0 < d := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
      obtain ⟨j,hj⟩ := localTest d a hd
      obtain ⟨q,hq,div⟩ := cov (s j) ⟨j,rfl⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨q,(hP q hq).1,div,Finset.dvd_prod_of_mem (fun z : ℕ => z) hq⟩) hj
    obtain ⟨F,hF,hbad⟩ := finite_obstruction r (Set.range s) ∅ noCover
    let idx (x : ℕ) := if hx : x ∈ F then (hF hx).choose else 0
    have back (x : ℕ) (hx : x ∈ F) : s (idx x) = x := by
      simpa [idx,hx] using (hF hx).choose_spec
    refine ⟨F.sup idx + 1,?_⟩
    intro d a hd hr
    by_contra! h
    apply hbad
    refine ⟨a,d.primeFactors,hr,fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,by simp⟩,?_⟩
    intro x hx
    have hi : idx x < F.sup idx + 1 := Nat.lt_succ_of_le (Finset.le_sup (f:=idx) hx)
    obtain ⟨p,hp,hdiv,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (h _ hi)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩,by simpa [back x hx] using hdiv⟩
  · intro h d a hd
    obtain ⟨_,hk⟩ := h d.primeFactors.card
    obtain ⟨j,_,hj⟩ := hk d a hd le_rfl
    exact ⟨j,hj⟩

/-- If all sufficiently large starting values have a Sophie Germain prime
shift, then each bound r admits a uniform prefix cutoff, valid for every
starting class of every modulus with at most r distinct prime divisors. One
prefix from this finite list produces primes at arbitrarily large starts in that class. -/
theorem uniform_prime_shifts_of_tail {A : ℕ}
    (cover : ∀ n > A, ∃ k : ℕ, 0 < k ∧ (n + A066818.partialSum k).Prime) (r : ℕ) :
    ∃ K : ℕ, ∀ d a : ℕ, 0 < d → d.primeFactors.card ≤ r →
      ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ ∀ B : ℕ, ∃ n > B, n ≡ a [MOD d] ∧
        (n+A066818.partialSum k).Prime := by
  let s := fun j => A066818.partialSum (j+1)
  have loc (d a : ℕ) (hd : 0 < d) : ∃ j, (a+s j).Coprime d := by
    let n := a + (A+d+1)*d
    have big : A+d+1 ≤ (A+d+1)*d := Nat.le_mul_of_pos_right _ hd
    have hr : n ≡ a [MOD d] := by dsimp [n]; simp [Nat.ModEq]
    obtain ⟨k,hk,hp⟩ := cover n (by dsimp [n]; omega)
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by dsimp [n]; omega))
    refine ⟨k-1,?_⟩
    have he : k-1+1 = k := by omega
    simpa only [s,he] using (show (a+A066818.partialSum k).Coprime d from
      (hr.add_right _).gcd_eq.symm.trans cop)
  obtain ⟨K,hK⟩ := (uniform_cutoffs_iff s).mp loc r
  refine ⟨K,?_⟩
  intro d a hd hcard
  obtain ⟨j,hj,hcop⟩ := hK d a hd hcard
  refine ⟨j+1,by omega,by omega,?_⟩
  intro B
  obtain ⟨p,hp,hprime,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (B+s j) hd.ne' hcop
  have he : p-s j+s j = p := Nat.sub_add_cancel (by omega)
  rw [← he] at hr
  exact ⟨p-s j,by omega,hr.add_right_cancel' _,by change (p-s j+s j).Prime; rwa [he]⟩

#print axioms uniform_cutoffs_iff
#print axioms uniform_prime_shifts_of_tail

end PrimeShiftCover
