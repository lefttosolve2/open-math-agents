import OMAReductions.R_Erdos203_erdos_203_R2
import Mathlib.Data.Nat.ChineseRemainder

-- CRT proof collaboratively checked by the Dec 2 Codex lanes.
-- Using the typed realize lemma from the Lean: debug Erdos396 lane.

open Finset
open scoped BigOperators

private theorem realize {D n : ℕ} (p a b r : Fin n → ℕ) (hD : 1 ≤ D)
    (pr : ∀ i, (p i).Prime) (h6 : ∀ i, ¬ p i ∣ 6) (hi : Function.Injective p)
    (hr : ∀ i, p i ∣ 2 ^ a i * 3 ^ b i * r i ^ D + 1) :
    ∃ x : ℕ, 5 ≤ x ∧ x.Coprime 6 ∧ (∀ i, p i < x ^ D) ∧
      (∀ i, p i ∣ 2 ^ a i * 3 ^ b i * x ^ D + 1) := by
  let m : Option (Fin n) → ℕ := fun o => o.elim 6 p
  let v : Option (Fin n) → ℕ := fun o => o.elim 1 r
  have hpos (o : Option (Fin n)) : 0 < m o := by
    cases o with
    | none => exact (by decide : 0 < (6 : ℕ))
    | some i => exact (pr i).pos
  have hp (i : Fin n) : (p i).Coprime 6 := by
    by_contra hn
    exact h6 i ((pr i).dvd_iff_not_coprime.mpr hn)
  have hw : Set.Pairwise (↑(univ : Finset (Option (Fin n)))) (fun i j => (m i).Coprime (m j)) := by
    intro i _ j _ hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact (hp j).symm
    | some i =>
      cases j with
      | none => exact hp i
      | some j => exact (Nat.coprime_primes (pr i) (pr j)).mpr (fun he => hij (congrArg some (hi he)))
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset v m univ (fun i _ => (hpos i).ne') hw
  let M := ∏ o : Option (Fin n), m o
  have hM : 0 < M := prod_pos fun i _ => hpos i
  have hmd (o : Option (Fin n)) : m o ∣ M := dvd_prod_of_mem m (mem_univ o)
  let x := z + 6 * M
  have hx5 : 5 ≤ x := by dsimp [x]; omega
  have hmod (o : Option (Fin n)) : x ≡ v o [MOD m o] := by
    have hzero : 6 * M ≡ 0 [MOD m o] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (hmd o) _)
    simpa [x] using (hz o (mem_univ o)).add hzero
  have hx6 : x.Coprime 6 := by
    change Nat.gcd x 6 = 1
    have he : x ≡ 1 [MOD 6] := hmod none
    simpa using he.gcd_eq
  refine ⟨x,hx5,hx6,?_,?_⟩
  · intro i
    have hpm : p i ≤ M := Nat.le_of_dvd hM (hmd (some i))
    have hxx : p i < x := by dsimp [x]; omega
    exact hxx.trans_le (by simpa using (Nat.pow_le_pow_right (by omega : 0 < x) hD : x ^ 1 ≤ x ^ D))
  · intro i
    have hi' : x ≡ r i [MOD p i] := hmod (some i)
    have hv := ((hi'.pow D).mul_left (2 ^ a i * 3 ^ b i)).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hv.trans (Nat.modEq_zero_iff_dvd.mpr (hr i)))

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R2.H2 := by

  intro D n p alpha beta r

  exact realize p alpha beta r
