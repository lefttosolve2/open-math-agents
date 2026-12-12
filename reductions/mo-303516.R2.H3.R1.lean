import OMAReductions.R_mo_303516_R2

/-!
# Ten smooth shifts give a finite local obstruction

Set b = 512t. If none of the ten powers d = 2^i works, then
N_i = a + 2^(9-i)t is (16 * 2^i)-smooth. Record the squarefree
part k_i and one prime divisor q_i (needed even if k_i = 1).

The sole remaining obstruction H3 has finite ranges. For a fixed
prime p the same residues u,v must work for ALL ten shifts, but
the residues can be chosen independently at different primes.
Moduli p², not just p, catch repeated shifts whose squarefree parts
are both units at p.
-/

namespace OMA.R_mo_303516_R2_H3_R1
open Finset

def H1 : Prop := ∀ N L : ℕ, 1 < N → Odd N →
    (∀ p : ℕ, p.Prime → p ∣ N → p ≤ L) →
    ∃ k x q : ℕ, N = k*x^2 ∧ k ∣ ∏ p ∈ (range (L+1)).filter Nat.Prime, p ∧
      k%8=N%8 ∧ q.Prime ∧ q≠2 ∧ q ≤ L ∧ q ∣ N

def H2 : Prop := ∀ a t : ℕ, ∀ k x q : Fin 10 → ℕ, a.Coprime t →
    (∀ i : Fin 10, a+2^(9-i.val)*t = k i*(x i)^2 ∧
      q i ∣ a+2^(9-i.val)*t ∧
      ∀ p : ℕ, p.Prime → p ∣ a+2^(9-i.val)*t → p ≤ 16*2^i.val) →
    ∀ p : ℕ, p.Prime → p≠2 → p ≤ 8192 →
    ∃ u v : ℕ, u < p^2 ∧ v < p^2 ∧ ¬ (p ∣ u ∧ p ∣ v) ∧
      ∀ i : Fin 10, (q i = p → p ∣ u+2^(9-i.val)*v) ∧
        (p ∣ u+2^(9-i.val)*v → p ≤ 16*2^i.val) ∧
        ∃ y : ℕ, y < p^2 ∧ u+2^(9-i.val)*v ≡ k i*y^2 [MOD p^2]

def H3 : Prop := ∀ r : ℕ, r < 8 → Odd r → ∀ k q : Fin 10 → ℕ,
    (∀ i : Fin 10, k i ∣ ∏ p ∈ (range (16*2^i.val+1)).filter Nat.Prime, p ∧
      k i%8=r ∧ (q i).Prime ∧ q i≠2 ∧ q i ≤ 16*2^i.val) →
    (∀ p : ℕ, p.Prime → p≠2 → p ≤ 8192 →
      ∃ u v : ℕ, u < p^2 ∧ v < p^2 ∧ ¬ (p ∣ u ∧ p ∣ v) ∧
        ∀ i : Fin 10, (q i = p → p ∣ u+2^(9-i.val)*v) ∧
          (p ∣ u+2^(9-i.val)*v → p ≤ 16*2^i.val) ∧
          ∃ y : ℕ, y < p^2 ∧ u+2^(9-i.val)*v ≡ k i*y^2 [MOD p^2]) →
    False

lemma scale (b : ℕ) (h : 4096 ∣ b) (i : Fin 10) :
    2^i.val ∣ b ∧ b / 2^i.val = 2^(9-i.val)*(b/512) := by
  have e : b = 2^i.val * (2^(9-i.val)*(b/512)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (show i.val ≤ 9 by omega)]
    exact (Nat.mul_div_cancel' (by omega : 512 ∣ b)).symm
  exact ⟨⟨_,e⟩,Nat.div_eq_of_eq_mul_right (by positivity) e⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_303516_R2.H3 := by
  intro h₁ h₂ h₃ a b cp ho dv lo hi
  by_contra none
  let t := b/512
  have te : 8 ∣ t := by dsimp [t]; omega
  have ct := cp.of_dvd_right (Nat.div_dvd_of_dvd (by omega : 512 ∣ b))
  let N (i : Fin 10) := a+2^(9-i.val)*t
  have sm (i : Fin 10) (p : ℕ) (pr : p.Prime) (dp : p ∣ N i) : p ≤ 16*2^i.val := by
    by_contra! lt
    obtain ⟨db,eq⟩ := scale b dv i
    exact none ⟨2^i.val,p,by positivity,db,pr,by rw [eq];exact dp,lt⟩
  have same (i : Fin 10) : N i%8=a%8 := by
    have h : 8 ∣ 2^(9-i.val)*t := dvd_mul_of_dvd_right te _
    unfold N
    omega
  have large (i : Fin 10) : 1 < N i :=
    lt_of_lt_of_le (by omega : 1 < a) (Nat.le_add_right _ _)
  have odd (i : Fin 10) : Odd (N i) := by
    rw [Nat.odd_iff]
    have := Nat.odd_iff.mp ho
    have := same i
    omega
  choose k x q h using fun i : Fin 10 => h₁ (N i) (16*2^i.val) (large i) (odd i) (sm i)
  refine h₃ (a%8) (by omega) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho;omega)) k q ?_
    (h₂ a t k x q ct ?_)
  · intro i
    obtain ⟨_,dk,r,pr,ne,le,_⟩ := h i
    exact ⟨dk,r.trans (same i),pr,ne,le⟩
  · intro i
    obtain ⟨eq,_,_,_,_,_,d⟩ := h i
    exact ⟨eq,d,sm i⟩

end OMA.R_mo_303516_R2_H3_R1
