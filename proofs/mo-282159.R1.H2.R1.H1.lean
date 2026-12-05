import OMAReductions.R_mo_282159_R1_H2_R1
import Mathlib

-- Credit: @para1lel

namespace WalkLocalPowers

private def residueMask (xs : List ℕ) : ℕ := xs.foldr (fun x acc => 2 ^ x ||| acc) 0

private theorem testBit_residueMask (xs : List ℕ) (j : ℕ) :
    (residueMask xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [residueMask]
  | cons x xs ih =>
    change (2 ^ x ||| residueMask xs).testBit j = true ↔ _
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def reachable (m d start : ℕ) : ℕ → List ℕ
  | 0 => List.range m
  | t + 1 =>
    let products := residueMask ((reachable m d start t).map fun x => (x * (x + (start + t) + d)) % m)
    (List.range m).filter fun y => products.testBit (((start + t) * y) % m)

private def verified (m start : ℕ) : Bool :=
  (List.range m).all fun d => (reachable m d start (m - start)).all fun x => (x * (x + d)) % m == 0

private theorem mem_reachable (m d q start : ℕ) (walk : ℕ → ℕ) (hm : 0 < m)
    (hstart : 0 < start)
    (history : ∀ i, 0 < i → i < m * (q + 1) →
      i * walk (i + 1) = walk i * (walk i + i + d)) :
    ∀ t, start + t ≤ m → walk (m * q + (start + t)) % m ∈ reachable m (d % m) start t := by
  intro t
  induction t with
  | zero => exact fun _ => List.mem_range.mpr (Nat.mod_lt _ hm)
  | succ t ih =>
    intro ht
    let i := m * q + (start + t)
    have hrec := history i (by dsimp [i]; omega) (by dsimp [i]; rw [Nat.mul_succ]; omega)
    have hi : i ≡ start + t [MOD m] := Nat.ModEq.modulus_mul_add
    have hx := Nat.mod_modEq (walk i) m
    have hy := Nat.mod_modEq (walk (i + 1)) m
    have hd := Nat.mod_modEq d m
    have hproduct : (start + t) * (walk (i + 1) % m) ≡
        (walk i % m) * (walk i % m + (start + t) + d % m) [MOD m] := by
      calc
        _ ≡ i * walk (i + 1) [MOD m] := hi.symm.mul hy
        _ ≡ walk i * (walk i + i + d) [MOD m] := hrec ▸ Nat.ModEq.rfl
        _ ≡ _ [MOD m] := hx.symm.mul ((hx.symm.add hi).add hd.symm)
    have hix : walk i % m ∈ reachable m (d % m) start t := ih (by omega)
    have hindex : m * q + (start + (t + 1)) = i + 1 := by dsimp [i]; omega
    rw [hindex]
    simp only [reachable, List.mem_filter, List.mem_range, testBit_residueMask, List.mem_map]
    exact ⟨Nat.mod_lt _ hm, walk i % m, hix, hproduct.symm⟩

private theorem dvd_of_verified (m start d N : ℕ) (walk : ℕ → ℕ)
    (hstart : 0 < start) (hbound : start ≤ m) (hN : 0 < N) (hdvd : m ∣ N)
    (hverified : verified m start = true)
    (history : ∀ i, 0 < i → i < N → i * walk (i + 1) = walk i * (walk i + i + d)) :
    m ∣ walk N * (walk N + d) := by
  have hm := hstart.trans_le hbound
  obtain ⟨q, rfl⟩ := hdvd
  cases q with
  | zero => simp at hN
  | succ q =>
    have ht : start + (m - start) = m := by omega
    have hindex : m * q + (start + (m - start)) = m * (q + 1) := by
      rw [ht, Nat.mul_succ]
    have hx := mem_reachable m d q start walk hm hstart history (m - start) ht.le
    rw [hindex] at hx
    have hcheck := List.all_eq_true.mp hverified (d % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have hzero := List.all_eq_true.mp hcheck _ hx
    have hres := Nat.mod_modEq (walk (m * (q + 1))) m
    have hd := Nat.mod_modEq d m
    have hmod := hres.mul (hres.add hd)
    exact Nat.dvd_of_mod_eq_zero (Eq.trans hmod.symm (beq_iff_eq.mp hzero))

private def windowLength : ℕ → ℕ
  | 0 => 0
  | 1 | 2 => 1
  | 3 | 4 => 3
  | 5 => 7
  | _ => 23

/-- The recurrence forces the desired divisibility for the first six powers of two. -/
theorem pow_two_dvd (d N e : ℕ) (walk : ℕ → ℕ) (he : e ≤ 6)
    (hN : 0 < N) (hdvd : 2 ^ e ∣ N)
    (history : ∀ i, 0 < i → i < N → i * walk (i + 1) = walk i * (walk i + i + d)) :
    2 ^ e ∣ walk N * (walk N + d) := by
  let m := 2 ^ e
  let start := m - windowLength e
  have hcheck : 0 < start ∧ start ≤ m ∧ verified m start = true := by
    dsimp only [m, start]
    interval_cases e <;> decide +kernel
  exact dvd_of_verified m start d N walk hcheck.1 hcheck.2.1 hN hdvd hcheck.2.2 history

end WalkLocalPowers

theorem OMA.solution : OMA.R_mo_282159_R1_H2_R1.H1 :=
  WalkLocalPowers.pow_two_dvd
