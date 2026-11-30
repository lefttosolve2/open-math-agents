import A24Residual
import A24Supply

/-! Preservation of the remaining powers and their arithmetic restrictions. -/
namespace Erdos1052.Fifth73.Search

structure Remainder (n : ℕ) (s : State) (R : Finset ℕ) : Prop where
  subset : R ⊆ remaining n
  previous : ∀ p ∈ R, s.after < powerAt n p
  minima : ∀ p ∈ R, get s.minima p ≤ n.factorization p
  residual : residualInvariant n R s
  supply : supplyInvariant n R s

private theorem allowed_power {n p : ℕ} (c : Case n) {s : State} {R : Finset ℕ}
    (h : Remainder n s R) (hp : p ∈ R) : admissible s p (n.factorization p) = true := by
  have rem := h.subset hp
  have prev := h.previous p hp
  have mod := remaining_allowed_mod c h.supply hp rem
  have cut : (p=17 ∨ p=37) → n.factorization p ≠ 2 := by
    rintro (rfl | rfl)
    · exact excluded17 c
    · intro e
      have y : powerAt n 37=1369 := by rw [powerAt,e]; decide
      have impossible := exceptional_residue c rem (by rw [y])
      rw [y] at impossible
      exact (by decide : ¬ (1369 : ℕ)%25=14) impossible
  change s.after < p^n.factorization p at prev
  change allowedMod s (p^n.factorization p) = true at mod
  simp [admissible,prev,mod]
  tauto

theorem actual_lower_exp {n p : ℕ} (c : Case n) {s : State} {R : Finset ℕ}
    (h : Remainder n s R) (hp : p ∈ R) : lowerExp s p ≤ n.factorization p := by
  obtain ⟨prime,even,_,big⟩ := remaining_spec c (h.subset hp)
  have pos := factor_positive (Finset.mem_sdiff.mp (h.subset hp)).1
  have b := h.supply p prime (by omega)
  obtain ⟨k,eq⟩ := even
  exact lowerExp_le ⟨k,eq⟩ (by omega) (h.minima p hp) (by omega) (allowed_power c h hp)

theorem Remainder.exact {n p e after : ℕ} {s : State} {R : Finset ℕ}
    (h : Remainder n s R) (hp : p ∈ R) (he : n.factorization p=e)
    (prev : ∀ q ∈ R.erase p, after < powerAt n q) :
    Remainder n (setExact s p e after) (R.erase p) :=
  ⟨fun _ hq => h.subset (Finset.mem_erase.mp hq).2,prev,
    fun q hq => h.minima q (Finset.mem_erase.mp hq).2,
    residual_erase h.residual hp he after,supply_erase h.supply hp he after⟩

def raiseFloor (s : State) (p : ℕ) : State :=
  {s with minima := (p,max (lowerExp s p) 6)::s.minima}

theorem Remainder.raise {n p : ℕ} {s : State} {R : Finset ℕ}
    (h : Remainder n s R) (bound : p ∈ R → max (lowerExp s p) 6 ≤ n.factorization p) :
    Remainder n (raiseFloor s p) R := by
  refine ⟨h.subset,h.previous,?_,h.residual,h.supply⟩
  intro q hq
  by_cases eq : q=p
  · subst q; simpa [get,raiseFloor] using bound hq
  · simpa [get,raiseFloor,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using h.minima q hq

/-- In the small-prime phase every possible remainder passes to an actual
child. An absent base keeps the same remainder, an exact power removes it. -/
theorem small_survival {n p : ℕ} (c : Case n) {s : State} {R : Finset ℕ}
    (h : Remainder n s R) (child : State → Bool)
    (ih : ∀ s' R', Remainder n s' R' → child s'=false) :
    smallBranches (lowerExp s p) (fun e => allowedMod s (p^e))
      (fun e => child (setExact s p e s.after)) (child (raiseFloor s p)) = false := by
  by_cases hp : p ∈ R
  · obtain ⟨_,⟨k,hk⟩,_,_⟩ := remaining_spec c (h.subset hp)
    have pos := factor_positive (Finset.mem_sdiff.mp (h.subset hp)).1
    apply smallBranches_preserve _ (n.factorization p) _ _ _ (by omega) (by omega)
      (actual_lower_exp c h hp) (remaining_allowed_mod c h.supply hp (h.subset hp))
    · intro _
      exact ih _ _ (h.exact hp rfl (fun q hq => h.previous q (Finset.mem_erase.mp hq).2))
    · intro large
      exact ih _ _ (h.raise fun _ => large)
  · rw [ih _ _ (h.raise (p:=p) (fun mem => (hp mem).elim))]
    exact smallBranches_absent _ _ _

private theorem power_injective {n : ℕ} {p q : ℕ} (c : Case n)
    (hp : p ∈ remaining n) (hq : q ∈ remaining n) (eq : powerAt n p=powerAt n q) :
    p=q := by
  have pp := (remaining_spec c hp).1
  have qp := (remaining_spec c hq).1
  have pos := factor_positive (Finset.mem_sdiff.mp hp).1
  have div : p ∣ powerAt n p := dvd_pow_self _ (by omega : n.factorization p ≠ 0)
  rw [eq] at div
  exact (Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow div)

/-- Ordered phase: after choosing a base with least power, all other powers
are strictly larger, so advancing the lower endpoint keeps the same number. -/
theorem ordered_survival {n p : ℕ} (c : Case n) {s : State} {R : Finset ℕ}
    (h : Remainder n s R) (hp : p ∈ R)
    (least : ∀ q ∈ R, powerAt n p ≤ powerAt n q) (gap : s.den < s.num)
    (child : State → Bool) (ih : ∀ s' R', Remainder n s' R' → child s'=false) :
    powerBranches p (lowerExp s p)
      (max (s.after+1) ((s.den+(s.num-s.den)-1)/(s.num-s.den)))
      (s.slots*s.num/(s.num-s.den)-1) (fun e => allowedMod s (p^e))
      (fun e => child (setExact s p e (p^e))) = false := by
  obtain ⟨prime,⟨k,hk⟩,_,_⟩ := remaining_spec c (h.subset hp)
  obtain ⟨lo,hi⟩ := least_in_interval h.residual hp least
    (fun q hq => Nat.pow_pos (remaining_spec c (h.subset hq)).1.pos) gap (h.previous p hp)
  apply powerBranches_preserve _ (n.factorization p) _ _ _ _ _ prime.two_le (by omega)
    (actual_lower_exp c h hp) lo hi (remaining_allowed_mod c h.supply hp (h.subset hp))
  apply ih _ _ (h.exact hp rfl ?_)
  intro q hq
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
  exact lt_of_le_of_ne (least q mem) (fun eq => ne (power_injective c (h.subset hp) (h.subset mem) eq).symm)

end Erdos1052.Fifth73.Search
