import OMAReductions.R_oeis_a329412_R1

/-!
When no old pair sums to a prime, two of the three old terms have the same
parity. Place the new term in a progression where the sum with the remaining
term has a prescribed prime divisor. Modulus 2 works for mixed parity. For
three terms of one parity, choose a prime modulus larger than all three terms.
The two hypotheses are prime-pair statements for the two types of even gap
modulo 3. The induction also supplies positivity and distinctness at every stage.
-/

namespace OMA.R_oeis_a329412_R1_H2_R1

/-- Prime pairs with gap divisible by six in an admissible progression. -/
def H1 : Prop :=
  ∀ x y q r : ℕ, x < y → x % 2 = y % 2 → 3 ∣ y - x → q.Prime →
    ¬ q ∣ r + x → ¬ q ∣ r + y → ∀ B : ℕ,
    ∃ m > B, m ≡ r [MOD q] ∧ (m + x).Prime ∧ (m + y).Prime

/-- Prime pairs with even gap indivisible by three in an admissible progression. -/
def H2 : Prop :=
  ∀ x y q r : ℕ, x < y → x % 2 = y % 2 → ¬ 3 ∣ y - x → q.Prime →
    ¬ q ∣ r + x → ¬ q ∣ r + y → ∀ B : ℕ,
    ∃ m > B, m ≡ r [MOD q] ∧ (m + x).Prime ∧ (m + y).Prime

open OMA.S_oeis_a329412 OMA.R_oeis_a329412_R1

private theorem same_parity_composite {x y : ℕ} (h : x % 2 = y % 2)
    (hlarge : 2 < x + y) : ¬ (x + y).Prime := by
  intro hp
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

-- Adapted from @sashaMSU's one-prime extension in proofs/oeis-a329412.R1.H1.lean.
private theorem one_prime (x y z B : ℕ) (hyz : y % 2 = z % 2) (hxy : x % 2 ≠ y % 2) :
    ∃ m > B, (m + x).Prime ∧ ¬ (m + y).Prime ∧ ¬ (m + z).Prime := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + x + 3)
  let m := p - x
  have hmx : m + x = p := Nat.sub_add_cancel (by omega)
  have hm : B + 3 ≤ m := by dsimp [m]; omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hmy : m % 2 = y % 2 := by omega
  exact ⟨m, by omega, hmx.symm ▸ hp, same_parity_composite hmy (by omega),
    same_parity_composite (hmy.trans hyz) (by omega)⟩

private theorem divisor_avoids_offset {q z x : ℕ} (hz : z < q) (hx : x < q)
    (hxz : x ≠ z) : ¬ q ∣ q - z % q + x := by
  rw [Nat.mod_eq_of_lt hz]
  rintro ⟨k, hk⟩
  have hlo : 0 < q - z + x := by omega
  have hhi : q - z + x < q * 2 := by omega
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hklt : k < 2 := by
    by_contra! h
    exact (not_le_of_gt hhi) (hk ▸ Nat.mul_le_mul_left q h)
  have : k = 1 := by omega
  simp [this] at hk
  omega

private theorem prime_pair (h1 : H1) (h2 : H2) (x y z B : ℕ) (hxy : x < y)
    (hp : x % 2 = y % 2) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ m > B, (m + x).Prime ∧ (m + y).Prime ∧ ¬ (m + z).Prime := by
  have choose (q : ℕ) (hq : q.Prime) (hx : ¬ q ∣ q - z % q + x)
      (hy : ¬ q ∣ q - z % q + y) :
      ∃ m > B, (m + x).Prime ∧ (m + y).Prime ∧ ¬ (m + z).Prime := by
    obtain ⟨m, hm, hmod, hpx, hpy⟩ :
        ∃ m > B + q, m ≡ q - z % q [MOD q] ∧ (m + x).Prime ∧ (m + y).Prime := by
      by_cases hgap : 3 ∣ y - x
      · exact h1 x y q _ hxy hp hgap hq hx hy _
      · exact h2 x y q _ hxy hp hgap hq hx hy _
    have hd := Nat.modEq_zero_iff_dvd.mpr (dvd_sub_mod_add (w := z) hq.pos)
    have hmz := Nat.modEq_zero_iff_dvd.mp ((hmod.add_right z).trans hd)
    exact ⟨m, by omega, hpx, hpy, Nat.not_prime_of_dvd_of_lt hmz hq.two_le (by omega)⟩
  by_cases hpar : x % 2 = z % 2
  · obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (x + y + z + 1)
    exact choose q hq (divisor_avoids_offset (by omega) (by omega) hxz)
      (divisor_avoids_offset (by omega) (by omega) hyz)
  · exact choose 2 Nat.prime_two (by omega) (by omega)

private theorem prime_pair_unordered (h1 : H1) (h2 : H2) (x y z B : ℕ) (hne : x ≠ y)
    (hp : x % 2 = y % 2) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ m > B, (m + x).Prime ∧ (m + y).Prime ∧ ¬ (m + z).Prime := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact prime_pair h1 h2 x y z B hlt hp hxz hyz
  · obtain ⟨m, hm, hy, hx, hz⟩ := prime_pair h1 h2 y x z B hgt hp.symm hyz hxz
    exact ⟨m, hm, hx, hy, hz⟩

private theorem stage_exists (h1 : H1) (h2 : H2) (N : ℕ) (hN : 3 ≤ N) :
    ∃ m, 1 ≤ m ∧ m ∉ tab N ∧ primeSums (a (N - 2)) (a (N - 1)) (a N) m = 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain rfl | hlarge := eq_or_lt_of_le hN
    · exact Ext_two (N := 3) (by decide) primeSums3_base
    let x := a (N - 2)
    let y := a (N - 1)
    let z := a N
    let old := (([x + y, x + z, y + z] : List ℕ).filter (fun s => decide s.Prime)).length
    have hcap := primeSums3_le_two_of_adm (N := N) (by omega)
      (ih (N - 1) (by omega) (by omega))
    change old ≤ 2 at hcap
    have hspec (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
        1 ≤ a i ∧ a i ∉ tab (i - 1) := by
      have hval : a i = next (tab (i - 1)) := by
        simpa only [Nat.sub_add_cancel hi] using a_succ (i - 1)
      rw [hval]
      by_cases hsmall : i - 1 < 3
      · exact ⟨next_small_pos hsmall, next_small_not_mem hsmall⟩
      · have hmem := mem_Adm_next (N := i - 1) (by omega) (ih (i - 1) (by omega) (by omega))
        exact ⟨hmem.1, hmem.2.1⟩
    have distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) : a i ≠ a j := by
      intro he
      exact (hspec j (by omega) hj).2 (he ▸ tab_subset (by omega) (a i) (a_mem_tab_self hi))
    have hxy : x ≠ y := distinct (by omega) (by omega) (by omega)
    have hxz : x ≠ z := distinct (by omega) (by omega) (by omega)
    have hyz : y ≠ z := distinct (by omega) (by omega) (by omega)
    have hx : 1 ≤ x := (hspec (N - 2) (by omega) (by omega)).1
    have hy : 1 ≤ y := (hspec (N - 1) (by omega) (by omega)).1
    have hz : 1 ≤ z := (hspec N (by omega) le_rfl).1
    have assemble {m : ℕ} (hm : (tab N).sum < m)
        (hc : (([m + x, m + y, m + z] : List ℕ).filter (fun s => decide s.Prime)).length + old = 2) :
        ∃ m, 1 ≤ m ∧ m ∉ tab N ∧ primeSums x y z m = 2 := by
      refine ⟨m, by omega, fun hmem => (not_le_of_gt hm) (List.le_sum_of_mem hmem), ?_⟩
      rw [primeSums_eq_last]
      exact hc
    by_cases htwo : old = 2
    · exact Ext_two hN htwo
    by_cases hone : old = 1
    · have hmix : ¬ (x % 2 = y % 2 ∧ x % 2 = z % 2) := by
        rintro ⟨hxy', hxz'⟩
        have h1' := same_parity_composite hxy' (by omega)
        have h2' := same_parity_composite hxz' (by omega)
        have h3' := same_parity_composite (hxy'.symm.trans hxz') (by omega)
        simp [old, h1', h2', h3'] at hone
      by_cases hxy' : x % 2 = y % 2
      · have hzx' : z % 2 ≠ x % 2 := fun h => hmix ⟨hxy', h.symm⟩
        obtain ⟨m, hm, hz', hx', hy'⟩ := one_prime z x y (tab N).sum hxy' hzx'
        exact assemble hm (by simp [hx', hy', hz', hone])
      · by_cases hxz' : x % 2 = z % 2
        · obtain ⟨m, hm, hy', hx', hz'⟩ := one_prime y x z (tab N).sum hxz' (Ne.symm hxy')
          exact assemble hm (by simp [hx', hy', hz', hone])
        · have hyz' : y % 2 = z % 2 := by omega
          obtain ⟨m, hm, hx', hy', hz'⟩ := one_prime x y z (tab N).sum hyz' hxy'
          exact assemble hm (by simp [hx', hy', hz', hone])
    · have hzero : old = 0 := by omega
      by_cases hxy' : x % 2 = y % 2
      · obtain ⟨m, hm, hx', hy', hz'⟩ := prime_pair_unordered h1 h2 x y z (tab N).sum hxy hxy' hxz hyz
        exact assemble hm (by simp [hx', hy', hz', hzero])
      · by_cases hxz' : x % 2 = z % 2
        · obtain ⟨m, hm, hx', hz', hy'⟩ :=
            prime_pair_unordered h1 h2 x z y (tab N).sum hxz hxz' hxy hyz.symm
          exact assemble hm (by simp [hx', hy', hz', hzero])
        · have hyz' : y % 2 = z % 2 := by omega
          obtain ⟨m, hm, hy', hz', hx'⟩ :=
            prime_pair_unordered h1 h2 y z x (tab N).sum hyz hyz' hxy.symm hxz.symm
          exact assemble hm (by simp [hx', hy', hz', hzero])

theorem main : H1 → H2 → OMA.R_oeis_a329412_R1.H2 := by
  intro h1 h2 N hN _
  exact stage_exists h1 h2 N hN

end OMA.R_oeis_a329412_R1_H2_R1
