import OMAStatements.S_mo_291531

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_291531_aux

private def oddPrimes200 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13]

private def hasNoSmallDiv (p : ℕ) : Bool :=
  smallDivs.all (fun d => decide (p ≤ d) || (p % d != 0))

private lemma hasNoSmallDiv_of_prime {p : ℕ} (hp : p.Prime) : hasNoSmallDiv p = true := by
  rw [hasNoSmallDiv, List.all_eq_true]
  intro d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases hpd : p ≤ d
  · exact Or.inl hpd
  · right
    have hd2 : 2 ≤ d := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma range200_check :
    (List.range 200).all
      (fun p => decide (p < 3) || !hasNoSmallDiv p || decide (p ∈ oddPrimes200)) = true := by
  decide

private lemma mem_oddPrimes200 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp200 : p < 200) :
    p ∈ oddPrimes200 := by
  have h := List.all_eq_true.mp range200_check p (List.mem_range.mpr hp200)
  have hnd := hasNoSmallDiv_of_prime hp
  simp only [hnd, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (a * half) % m else half

private def invMod (p j : ℕ) : ℕ := powModFuel 9 (j % p) (p - 2) p

private def sumModAux (p r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 5 = r then invMod p (n + 1) + sumModAux p r n
    else sumModAux p r n

private def allInvOk (p : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 3 then ((n + 1) * invMod p (n + 1) % p == 1) else true)
      && allInvOk p n

private def checkPrime (p : ℕ) : Bool :=
  allInvOk p ((p - 1) / 2) &&
    ((sumModAux p 1 ((p - 1) / 2) % p != sumModAux p 3 ((p - 1) / 2) % p) == (p != 17))

private lemma oddPrimes200_check : oddPrimes200.all checkPrime = true := by
  decide

private lemma allInvOk_spec {p : ℕ} :
    ∀ {n j : ℕ}, allInvOk p n = true → 1 ≤ j → j ≤ n → (j % 5 = 1 ∨ j % 5 = 3) →
      j * invMod p j % p = 1
  | 0, _, _, hj1, hj0, _ => by omega
  | n + 1, j, h, hj1, hjn, hmod5 => by
    simp only [allInvOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
    · simpa [hmod5] using h.1
    · exact allInvOk_spec h.2 hj1 (Nat.lt_succ_iff.mp hlt) hmod5

private lemma sum_Icc_eq_sumModAux (p r : ℕ) :
    ∀ n : ℕ,
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j % 5 = r), invMod p j = sumModAux p r n
  | 0 => by simp [sumModAux]
  | n + 1 => by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ (Finset.Icc 1 n).filter (fun j => j % 5 = r) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.filter_insert, sumModAux]
    split_ifs with h
    · rw [Finset.sum_insert hnotmem, sum_Icc_eq_sumModAux p r n]
    · exact sum_Icc_eq_sumModAux p r n

private lemma sum_inv_eq_cast_sumModAux {p r : ℕ} (hp : p.Prime)
    (hr : r = 1 ∨ r = 3) (hinv : allInvOk p ((p - 1) / 2) = true) :
    (∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = r), ((j : ℕ) : ZMod p)⁻¹) =
      ((sumModAux p r ((p - 1) / 2) : ℕ) : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  calc
    ∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = r), ((j : ℕ) : ZMod p)⁻¹
        = ∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = r),
            ((invMod p j : ℕ) : ZMod p) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          have hmod5 : j % 5 = 1 ∨ j % 5 = 3 := by rcases hr with rfl | rfl <;> simp [hj.2]
          have hmul : j * invMod p j % p = 1 :=
            allInvOk_spec hinv hj.1.1 hj.1.2 hmod5
          have h1 : (j : ZMod p) * (invMod p j : ZMod p) = 1 := by
            rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmul, Nat.cast_one]
          have hj0 : (j : ZMod p) ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at h1
            exact zero_ne_one h1
          exact mul_left_cancel₀ hj0 (by rw [mul_inv_cancel₀ hj0, h1])
    _ = ((∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = r), invMod p j : ℕ) : ZMod p) := by
          rw [Nat.cast_sum]
    _ = ((sumModAux p r ((p - 1) / 2) : ℕ) : ZMod p) := by
          rw [sum_Icc_eq_sumModAux]

end OMA_mo_291531_aux

theorem OMA.solution : type_of% @OMA.S_mo_291531.main := by
  intro p hp hp3 hp200
  have hmem := OMA_mo_291531_aux.mem_oddPrimes200 hp hp3 hp200
  have hchk := List.all_eq_true.mp OMA_mo_291531_aux.oddPrimes200_check p hmem
  simp only [OMA_mo_291531_aux.checkPrime, Bool.and_eq_true] at hchk
  rw [OMA_mo_291531_aux.sum_inv_eq_cast_sumModAux hp (Or.inl rfl) hchk.1,
      OMA_mo_291531_aux.sum_inv_eq_cast_sumModAux hp (Or.inr rfl) hchk.1]
  rw [ne_eq, ZMod.natCast_eq_natCast_iff']
  have hiff : ((OMA_mo_291531_aux.sumModAux p 1 ((p - 1) / 2) % p !=
      OMA_mo_291531_aux.sumModAux p 3 ((p - 1) / 2) % p) = true) ↔ ((p != 17) = true) := by
    rw [beq_iff_eq.mp hchk.2]
  simpa only [bne_iff_ne, ne_eq] using hiff
