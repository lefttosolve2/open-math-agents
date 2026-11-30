import A24Bound

/-! A realizable state cannot be closed by the recursive search. -/
namespace Erdos1052.Fifth73.Search
open Finset

theorem visit_preserves {n : ℕ} (c : Case n) (d : Data) (fuel : ℕ) :
    ∀ s small R, Remainder n s R → Inventory n d s R → visit d fuel s small = false := by
  induction fuel with
  | zero => intro; intros; rfl
  | succ fuel ih =>
    intro s small R h inv
    let must := owed d s
    let free := s.slots-must.length
    let large := largeLeft d s must
    have noExcess : s.fixed.any (fun (p,e) => get s.supplied p > e) = false := by
      apply List.any_eq_false.mpr
      rintro ⟨p,e⟩ hv
      obtain ⟨prime,odd⟩ := inv.fixedPrime _ hv
      have exp := inv.fixed _ hv
      have bound := h.supply p prime odd
      change ¬decide (get s.supplied p > e) = true
      change n.factorization p=e at exp
      rw [decide_eq_true_eq]
      rw [exp] at bound
      omega
    obtain ⟨fits,space⟩ := inventory_bounds inv h.residual.1
    have congr : must.any (fun p => p%4 != 1) = false := by
      apply List.any_eq_false.mpr
      intro p hp
      have pr := remaining_spec c (h.subset (owed_subset inv (List.mem_toFinset.mpr hp)))
      simp [pr.2.2.1]
    have allowed : ¬ (s.num:ℚ)/s.den > pivotEnvelope s must free large :=
      not_lt_of_ge (pruning_preserves c h inv)
    rw [visit]
    simp only [noExcess,Bool.false_eq_true,ite_false]
    change (if decide (must.length > s.slots) || must.any (fun p => p%4 != 1) then _ else _)=false
    have cost : ¬must.length>s.slots := Nat.not_lt_of_ge fits
    have enough : ¬free<large := Nat.not_lt_of_ge space
    simp only [congr,cost,decide_false,Bool.false_or,Bool.false_eq_true,ite_false]
    change (if free < large then true else _) = false
    rw [if_neg enough]
    have pos (p) (hp : p ∈ R) : 0 < powerAt n p := Nat.pow_pos (remaining_spec c (h.subset hp)).1.pos
    by_cases terminal : s.num ≤ s.den ∨ s.slots=0
    · obtain ⟨eq,slots⟩ := residual_terminal h.residual pos terminal
      simp [slots,eq]
    have gap : s.den < s.num := by omega
    have nonzero : s.slots ≠ 0 := by tauto
    simp only [show ¬s.num ≤ s.den by omega,decide_false,beq_eq_false_iff_ne.mpr nonzero,
      Bool.false_or,Bool.false_eq_true,ite_false]
    change (if (s.num:ℚ)/s.den > pivotEnvelope s must free large then true else _) = false
    rw [if_neg allowed]
    cases small with
    | cons p ps =>
      by_cases hp : p ∈ R
      · have rem := h.subset hp
        obtain ⟨_,⟨k,hk⟩,_,_⟩ := remaining_spec c rem
        have positive := factor_positive (Finset.mem_sdiff.mp rem).1
        apply smallBranches_preserve _ (n.factorization p) (fun e => allowedMod s (p^e)) _ _ (by omega) (by omega)
          (actual_lower_exp c h hp) (remaining_allowed_mod c h.supply hp rem)
        · intro _
          exact ih _ ps _ (h.exact hp rfl (fun q hq => h.previous q (Finset.mem_erase.mp hq).2))
            (inv.exact c hp rem rfl)
        · intro big
          exact ih _ ps _ (h.raise (fun _ => big))
            ⟨inv.mandatory,inv.supplied,inv.coverage,inv.available,inv.fixed,inv.fixedPrime,inv.high⟩
      · have other := ih (raiseFloor s p) ps R (h.raise (fun mem => (hp mem).elim))
          ⟨inv.mandatory,inv.supplied,inv.coverage,inv.available,inv.fixed,inv.fixedPrime,inv.high⟩
        change smallBranches _ _ _ (visit d fuel (raiseFloor s p) ps) = false
        rw [other]
        exact smallBranches_absent _ _ _
    | nil =>
      let lo := max (s.after+1) ((s.den+(s.num-s.den)-1)/(s.num-s.den))
      let hi := s.slots*s.num/(s.num-s.den)-1
      have nonempty := Finset.card_pos.mp (show 0<R.card by rw [h.residual.1]; omega)
      obtain ⟨p,hp,least⟩ := Finset.exists_min_image R (powerAt n) nonempty
      obtain ⟨lb,ub⟩ := least_in_interval h.residual hp least pos gap (h.previous p hp)
      change lo ≤ powerAt n p at lb
      change powerAt n p ≤ hi at ub
      have ok : ¬lo>hi := by omega
      let only := free == 0 || (free == large && decide (hi<1000001^2))
      let bases := if only then must else primesTo hi.sqrt
      change (if lo>hi then true else if !only && hi.sqrt>30000 then false else baseBranches bases _ _)=false
      rw [if_neg ok]
      split_ifs with limit
      · rfl
      obtain ⟨prime,⟨k,hk⟩,mod4,big⟩ := remaining_spec c (h.subset hp)
      have positive := factor_positive (Finset.mem_sdiff.mp (h.subset hp)).1
      have ple : p^2 ≤ hi :=
        (Nat.pow_le_pow_right prime.pos (show 2 ≤ n.factorization p by omega)).trans ub
      have listed : p ∈ bases := by
        dsimp [bases]
        split_ifs with restricted
        · apply only_mandatory inv h.residual.1 hp ple
          simpa [only] using restricted
        · exact primesTo_complete big mod4 prime (Nat.le_sqrt.mpr (by simpa [sq] using ple))
      apply baseBranches_preserve _ _ _ listed big mod4 (inv.available p hp)
      apply powerBranches_preserve _ (n.factorization p) _ _ _ (fun e => allowedMod s (p^e)) _ prime.two_le (by omega)
        (actual_lower_exp c h hp) lb ub (remaining_allowed_mod c h.supply hp (h.subset hp))
      have next : ∀ q ∈ R.erase p, powerAt n p < powerAt n q := by
        intro q hq
        obtain ⟨neq,hqr⟩ := Finset.mem_erase.mp hq
        apply lt_of_le_of_ne (least q hqr)
        intro eq
        have div : p ∣ powerAt n p := dvd_pow_self _ (by omega : n.factorization p ≠ 0)
        rw [eq] at div
        have qp := (remaining_spec c (h.subset hqr)).1
        exact neq ((Nat.prime_dvd_prime_iff_eq prime qp).mp (prime.dvd_of_dvd_pow div)).symm
      exact ih _ [] _ (h.exact hp rfl next) (inv.exact c hp (h.subset hp) rfl)

end Erdos1052.Fifth73.Search
