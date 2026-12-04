import OMAStatements.S_mo_105477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  open Nat Finset in
  intro z y a _ hcov
  let s := (range z).filter Prime
  let P := ∏ p ∈ s, p
  have hp (p : ℕ) (h : p ∈ s) : p < z ∧ p.Prime := by simpa [s] using h
  have hnz (p : ℕ) (h : p ∈ s) : p ≠ 0 := (hp p h).2.ne_zero
  have hcop : Set.Pairwise (↑s : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp' q hq' hn
    exact (Nat.coprime_primes (hp p hp').2 (hp q hq').2).2 hn
  let r (p : ℕ) := p - (z + a p) % p
  let t := chineseRemainderOfFinset r id s hnz hcop
  have ht : (t : ℕ) < P := chineseRemainderOfFinset_lt_prod r id hnz hcop
  have hP : 0 < P := by omega
  let v := if (t : ℕ) = 0 then P else (t : ℕ)
  have hv : 0 < v ∧ v ≤ P := by
    by_cases he : (t : ℕ) = 0 <;> simp [v,he] <;> omega
  have hD (p : ℕ) (pp : p.Prime) (hz : p < z) : p ∣ z + v + a p := by
    have hm : p ∈ s := mem_filter.mpr ⟨mem_range.mpr hz,pp⟩
    have hPd : p ∣ P := dvd_prod_of_mem id hm
    have hvr : v ≡ r p [MOD p] := by
      by_cases he : (t : ℕ) = 0
      · simpa [v,he] using hPd.modEq_zero_nat.trans (by simpa [he] using t.property p hm)
      · simpa [v,he] using t.property p hm
    have hr : p ∣ r p + (z + a p) := by
      have R := mod_add_div (z+a p) p
      have H := mod_lt (z+a p) pp.pos
      have E : r p + (z + a p) = p * (1 + (z+a p)/p) := by
        simp only [r, mul_add, mul_one]
        omega
      exact E.symm ▸ dvd_mul_right _ _
    apply modEq_zero_iff_dvd.1
    simpa [add_left_comm,add_comm,add_assoc] using
      (hvr.add (ModEq.refl (z+a p))).trans hr.modEq_zero_nat
  refine ⟨z+v,by omega,by change z+v ≤ z+P; omega,hD,?_⟩
  intro k hk hky hprime
  obtain ⟨p,pp,hpz,hpa⟩ := hcov k hk hky
  have hdiv : p ∣ z+v+k :=
    modEq_zero_iff_dvd.mp ((ModEq.refl (z+v)).add hpa |>.trans (hD p pp hpz).modEq_zero_nat)
  have he := (Nat.dvd_prime hprime).mp hdiv
  rcases he with ho|he
  · exact pp.ne_one ho
  · omega
