import OMAReductions.R_oeis_a331625_R1

namespace A9A331625

theorem card_div_prod (L : ℕ) (s : Finset (Fin L)) (e : Fin L → ℕ) :
    (∏ k ∈ s, Nat.nth Nat.Prime k ^ e k).divisors.card = ∏ k ∈ s, (e k + 1) := by
  have hP : ∀ k : Fin L, (Nat.nth Nat.Prime k).Prime := fun k => Nat.prime_nth_prime _
  have hinj : Function.Injective (fun k : Fin L => Nat.nth Nat.Prime k) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_prod _ s ?_]
  · exact Finset.prod_congr rfl fun k _ => ArithmeticFunction.sigma_zero_apply_prime_pow (hP k)
  · intro a _ b _ hab
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hP a) (hP b)).mpr (hinj.ne hab))

theorem key (w : List ℕ) (hw : ∀ x ∈ w, x.Prime) (i j : Fin w.length) (hij : i ≠ j)
    (heq : w.get i = w.get j)
    (hlt : Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j) :
    ∃ m : ℕ, 0 < m ∧ m.divisors.card = w.prod ∧
      m < ∏ k : Fin w.length, (Nat.nth Nat.Prime k) ^ (w.get k - 1) := by
  have hP : ∀ k : Fin w.length, (Nat.nth Nat.Prime k).Prime := fun k => Nat.prime_nth_prime _
  have hw2 : ∀ k : Fin w.length, 2 ≤ w.get k := fun k => (hw _ (List.get_mem w k)).two_le
  obtain ⟨q, hq⟩ : ∃ q, q = w.get i := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := by
    rw [hq]
    exact hw2 i
  rw [← hq] at hlt
  have hqj : w.get j = q := by rw [← heq, hq]
  obtain ⟨e, he⟩ : ∃ e : Fin w.length → ℕ,
      e = fun k => if k = i then q * q - 1 else if k = j then 0 else w.get k - 1 := ⟨_, rfl⟩
  have hei : e i = q * q - 1 := by
    rw [he]
    simp
  have hej : e j = 0 := by
    rw [he]
    simp [Ne.symm hij]
  have hek : ∀ k ∈ (Finset.univ.erase i).erase j, e k = w.get k - 1 := by
    intro k hk
    have hkj := Finset.ne_of_mem_erase hk
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [he]
    simp [hki, hkj]
  have hsplit : ∀ f : Fin w.length → ℕ,
      ∏ k, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  have hQ : q ≤ q * q := Nat.le_mul_self q
  have hexp : q * q - 1 = (q - 1) + q * (q - 1) := by
    have := Nat.mul_sub_one q q
    omega
  refine ⟨∏ k : Fin w.length, (Nat.nth Nat.Prime (k : ℕ)) ^ (e k), ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun k _ => pow_pos (hP k).pos _
  · have hprod : ∏ k : Fin w.length, w.get k = w.prod := by
      simp only [List.get_eq_getElem]
      exact Fin.prod_univ_getElem w
    have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, e k + 1 = w.get k := by
      intro k hk
      rw [hek k hk]
      have := hw2 k
      omega
    rw [card_div_prod, ← hprod, hsplit, hsplit, hei, hej, hqj, ← hq,
      Finset.prod_congr rfl hrest]
    have h1 : q * q - 1 + 1 = q * q := by omega
    rw [h1]
    ring
  · have hrest : ∀ k ∈ (Finset.univ.erase i).erase j,
        Nat.nth Nat.Prime k ^ e k = Nat.nth Nat.Prime k ^ (w.get k - 1) := by
      intro k hk
      rw [hek k hk]
    rw [hsplit, hsplit, hei, hej, hqj, ← hq,
      Finset.prod_congr rfl hrest]
    obtain ⟨R, hR⟩ : ∃ R, R = ∏ k ∈ (Finset.univ.erase i).erase j,
        Nat.nth Nat.Prime k ^ (w.get k - 1) := ⟨_, rfl⟩
    rw [← hR]
    have hRpos : 0 < R := by
      rw [hR]
      exact Finset.prod_pos fun k _ => pow_pos (hP k).pos _
    obtain ⟨a, ha⟩ : ∃ a, a = Nat.nth Nat.Prime i := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Nat.nth Nat.Prime j := ⟨_, rfl⟩
    rw [← ha, ← hb]
    rw [← ha, ← hb] at hlt
    have hapos : 0 < a ^ (q - 1) := by
      rw [ha]
      exact pow_pos (hP i).pos _
    have hlt2 : (a ^ q) ^ (q - 1) < b ^ (q - 1) := Nat.pow_lt_pow_left hlt (by omega)
    calc a ^ (q * q - 1) * (b ^ 0 * R) = a ^ (q - 1) * (a ^ q) ^ (q - 1) * R := by
          rw [hexp, pow_add, pow_mul]
          ring
      _ < a ^ (q - 1) * b ^ (q - 1) * R :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt2 hapos) hRpos
      _ = a ^ (q - 1) * (b ^ (q - 1) * R) := by ring

end A9A331625

open OMA.S_oeis_a331625 in
theorem OMA.solution : OMA.R_oeis_a331625_R1.H1 := by
  intro n hn hpair
  dsimp only at hpair
  obtain ⟨i, j, hij, heq, hlt⟩ := hpair
  have hw : ∀ x ∈ n.primeFactorsList.reverse, x.Prime := fun x hx =>
    Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hx)
  obtain ⟨m, hm0, hmc, hmlt⟩ := A9A331625.key _ hw i j hij heq hlt
  unfold Exceptional standardCandidate
  refine ⟨m, hm0, ?_, hmlt⟩
  rw [hmc, List.prod_reverse, Nat.prod_primeFactorsList hn.ne']
