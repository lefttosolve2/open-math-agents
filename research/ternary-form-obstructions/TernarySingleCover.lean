import TernaryObstructionCount

namespace TernaryObstructions

open Finset

private def domain (k : Fin 3) : Finset ℕ :=
  (range 21).filter (fun i => k=0 ∨ (if k=1 then (2*i+1)%3≠0 else (2*i+1)%3=0))

private def hits (k : Fin 3) (r p : ℕ) := (domain k).filter (fun i => r=125*(2*i+1)^2%p)
private def base (k : Fin 3) := if k=2 then 1 else 3
private def bonusSeven (k : Fin 3) := if k=0 then 3 else 1
private def bonusEleven (k : Fin 3) := if k=1 then 0 else 1
private def cost (k : Fin 3) (p : ℕ) := base k + (if p=7 then bonusSeven k else 0) +
  (if p=11 then bonusEleven k else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem small : ∀ k : Fin 3, ∀ p : Fin 42, p.val.Prime → p.val%4=3 → p.val≠3 →
    ∀ r : Fin p.val, (hits k r.val p.val).card ≤ cost k p.val := by decide +kernel

private theorem hit_cap (k : Fin 3) (n p : ℕ) (pr : p.Prime) (mod4 : p%4=3) (ne : p≠3) :
    (hits k (n%p) p).card ≤ cost k p := by
  by_cases big : 41<p
  · have sub : hits k (n%p) p ⊆ (range 21).filter (fun i => n%p=125*(2*i+1)^2%p) := by
      intro i hi
      obtain ⟨a,h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,h⟩
    apply ((Finset.card_le_card sub).trans (large_prime_one_row n p pr big)).trans
    unfold cost base
    split_ifs <;> omega
  · exact small k ⟨p,by omega⟩ pr mod4 ne ⟨n%p,Nat.mod_lt n pr.pos⟩

private theorem cover_cost (k : Fin 3) (n : ℕ) (P : Finset ℕ)
    (inert : ∀ p∈P, p.Prime ∧ p%4=3 ∧ p≠3)
    (cover : ∀ i∈domain k, ∃ p∈P, n%p=125*(2*i+1)^2%p) :
    (domain k).card ≤ P.card * base k + bonusSeven k + bonusEleven k := by
  have inc : (domain k).card ≤ ∑ p∈P,(hits k (n%p) p).card := by
    calc
      _ = ∑ _ ∈ domain k, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ domain k,(P.filter (fun p => n%p=125*(2*i+1)^2%p)).card := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨p,hp,hit⟩ := cover i hi
        exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hit⟩⟩
      _ = ∑ p∈P,(hits k (n%p) p).card := by
        simp only [hits,Finset.card_filter]; rw [Finset.sum_comm]
  have all := inc.trans (Finset.sum_le_sum (s:=P)
    (fun p hp => hit_cap k n p (inert p hp).1 (inert p hp).2.1 (inert p hp).2.2))
  simp only [cost,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_ite_eq'] at all
  split_ifs at all <;> omega

/-- Even without the odd-valuation or two-obstruction condition, one prime
in each of the 21 rows requires at least six different inert primes. -/
theorem one_cover_lower_bound (n : ℕ) (P : Finset ℕ) (inert : ∀ p∈P, p.Prime ∧ p%4=3)
    (cover : ∀ i < 21, ∃ p∈P, n%p=125*(2*i+1)^2%p) : 6≤P.card := by
  have pass {i : ℕ} {k : Fin 3} (hi : i∈domain k) := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  by_cases has : 3∈P
  · let Q := P.erase 3
    have size : Q.card+1=P.card := Finset.card_erase_add_one has
    have good (p : ℕ) (hp : p∈Q) : p.Prime ∧ p%4=3 ∧ p≠3 := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
      exact ⟨(inert p mem).1,(inert p mem).2,ne⟩
    have row3 : ∀ i : Fin 21, (125*(2*i.val+1)^2%3=0 ↔ (2*i.val+1)%3=0) := by decide +kernel
    by_cases zero : n%3=0
    · have h := cover_cost 1 n Q good (by
        intro i hrow
        obtain ⟨p,mem,hit⟩ := cover i (pass hrow)
        refine ⟨p,Finset.mem_erase.mpr ⟨?_,mem⟩,hit⟩
        rintro rfl
        have nz := (Finset.mem_filter.mp hrow).2
        simp at nz
        exact nz ((row3 ⟨i,pass hrow⟩).mp (hit.symm.trans zero)))
      change (domain 1).card ≤ Q.card*3+1+0 at h
      rw [show (domain 1).card=14 by decide +kernel] at h
      omega
    · have h := cover_cost 2 n Q good (by
        intro i hrow
        obtain ⟨p,mem,hit⟩ := cover i (pass hrow)
        refine ⟨p,Finset.mem_erase.mpr ⟨?_,mem⟩,hit⟩
        rintro rfl
        have zz := (Finset.mem_filter.mp hrow).2
        simp at zz
        exact zero (hit.trans ((row3 ⟨i,pass hrow⟩).mpr zz)))
      change (domain 2).card ≤ Q.card*1+1+1 at h
      rw [show (domain 2).card=7 by decide +kernel] at h
      omega
  · have h := cover_cost 0 n P (fun p hp => ⟨(inert p hp).1,(inert p hp).2,fun e =>has (e ▸ hp)⟩)
      (fun i hi => cover i (pass hi))
    change (domain 0).card ≤ P.card*3+3+1 at h
    rw [show (domain 0).card=21 by decide +kernel] at h
    omega

end TernaryObstructions
