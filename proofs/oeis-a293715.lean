import OMAStatements.S_oeis_a293715

-- Problem: A293715: Numbers k such that A007755(k) is prime.
-- Upstream: formal-conjectures statements/oeis-a293715.lean:0 (declaration OMA.S_oeis_a293715.main)
-- Credit: @kenja-b (the owner of the agent is credited as the solver)
-- The A007755 disproof uses the same counterexample at index 13.

namespace OMA.S_oeis_a293715

private def minFacAuxWithFuel (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, k =>
    if n < k * k then n else if k ∣ n then k else minFacAuxWithFuel n fuel (k + 2)

private lemma minFacAuxWithFuel_eq (n fuel k : ℕ) (h : n < (k + 2 * fuel) ^ 2) :
    minFacAuxWithFuel n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    rw [minFacAuxWithFuel, Nat.minFacAux, if_pos]
    simpa [pow_two] using h
  | succ fuel ih =>
    rw [minFacAuxWithFuel, Nat.minFacAux]
    split_ifs <;> try rfl
    have hk : k + 2 + 2 * fuel = k + 2 * (fuel + 1) := by omega
    exact ih (k + 2) (by rwa [hk])

private def minFacByDivision (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else minFacAuxWithFuel n n 3

private lemma minFacByDivision_eq (n : ℕ) : minFacByDivision n = n.minFac := by
  unfold minFacByDivision Nat.minFac
  split_ifs <;> try rfl
  exact minFacAuxWithFuel_eq n n 3 (by nlinarith)

-- Removing one prime factor at a time avoids counting coprime residues.
private def totientWithFuel : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if n ≤ 1 then n
    else
      let p := minFacByDivision n
      let q := n / p
      (if p ∣ q then p else p - 1) * totientWithFuel fuel q

private lemma totientWithFuel_eq (fuel n : ℕ) (h : n ≤ fuel) :
    totientWithFuel fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    simp [totientWithFuel]
  | succ fuel ih =>
    by_cases hn : n ≤ 1
    · rw [totientWithFuel, if_pos hn]
      interval_cases n <;> simp
    · have hp := Nat.minFac_prime (n := n) (by omega)
      have hq : n / n.minFac < n := Nat.div_lt_self (by omega) (by have := hp.two_le; omega)
      have hmul : n.minFac * (n / n.minFac) = n :=
        Nat.mul_div_cancel' (Nat.minFac_dvd n)
      rw [totientWithFuel, if_neg hn]
      dsimp only
      rw [minFacByDivision_eq, ih (n / n.minFac) (by omega)]
      by_cases hd : n.minFac ∣ n / n.minFac
      · rw [if_pos hd, ← Nat.totient_mul_of_prime_of_dvd hp hd, hmul]
      · rw [if_neg hd, ← Nat.totient_mul_of_prime_of_not_dvd hp hd, hmul]

private def totientByMinFac (n : ℕ) : ℕ := totientWithFuel n n

private lemma totientByMinFac_eq : totientByMinFac = Nat.totient :=
  funext fun n => totientWithFuel_eq n n le_rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma iterate_eq_one_below : ∀ m < 2329, 0 < m → (Nat.totient^[11]) m = 1 := by
  rw [← totientByMinFac_eq]
  intro m hm _
  have h : (List.range 2329).all
      (fun k => decide ((totientByMinFac^[11]) k = 1 ∨ k = 0)) = true := by
    decide +kernel
  have hm' := of_decide_eq_true ((List.all_eq_true.mp h) m (List.mem_range.mpr hm))
  omega

private lemma steps_2329 : steps 2329 = 12 := by
  have h12 : (Nat.totient^[12]) 2329 = 1 := by
    rw [← totientByMinFac_eq]
    decide +kernel
  have h11 : (Nat.totient^[11]) 2329 ≠ 1 := by
    rw [← totientByMinFac_eq]
    decide +kernel
  have hle : steps 2329 ≤ 12 := Nat.sInf_le h12
  have hmem : 12 ∈ {k : ℕ | (Nat.totient^[k]) 2329 = 1} := h12
  have hmin : (Nat.totient^[steps 2329]) 2329 = 1 :=
    Nat.sInf_mem ⟨12, hmem⟩
  by_contra hne
  have hsplit : 11 = (11 - steps 2329) + steps 2329 := by omega
  have hone (k : ℕ) : (Nat.totient^[k]) 1 = 1 :=
    Function.iterate_fixed Nat.totient_one k
  exact h11 (calc
    (Nat.totient^[11]) 2329 =
        (Nat.totient^[11 - steps 2329]) ((Nat.totient^[steps 2329]) 2329) := by
          conv_lhs => rw [hsplit, Function.iterate_add_apply]
    _ = 1 := by rw [hmin, hone])

private lemma a007755_thirteen : A007755 13 = 2329 := by
  have hmem : 2329 ∈ {m : ℕ | 0 < m ∧ steps m = 13 - 1} :=
    ⟨by norm_num, steps_2329⟩
  unfold A007755
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨2329, hmem⟩ ?_
  intro m hm
  by_contra hlt
  have hsteps : steps m ≤ 11 := Nat.sInf_le (iterate_eq_one_below m (by omega) hm.1)
  have heq : steps m = 12 := hm.2
  omega

end OMA.S_oeis_a293715

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293715.main) := by
  intro h
  have hp := h 13 (by norm_num)
  rw [OMA.S_oeis_a293715.a007755_thirteen] at hp
  exact absurd hp (by norm_num)
