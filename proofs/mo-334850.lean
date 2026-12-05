import OMAStatements.S_mo_334850
import Mathlib

/-!
# Proof for MO 334850 (Complementary Bell numbers `Bpm (24n + 14)` for `m = 1, 2, 3`)

We compute `Bpm n % 512` cleanly in the kernel via a tail-step Stirling recurrence modulo `512`
and 24-step verified row checkpoints checked by tail-recursive `listBeq` and 4-step `altSum4`,
prove it matches `OMA.S_mo_334850.Bpm n` modulo `512`, determine the exact `2`-adic valuations
`padicValInt 2 (Bpm (24 * i + 14))` for `1 ≤ i ≤ 7`, and verify all congruences for `m = 1, 2, 3`.
-/

namespace MO334850Proof

open OMA.S_mo_334850

private def stepList : ℕ → ℕ → List ℕ → List ℕ
  | _, prev, [] => [prev % 512]
  | k, prev, a :: t => ((k * a + prev) % 512) :: stepList (k + 1) a t

private def stepRow : List ℕ → List ℕ
  | [] => [1]
  | h :: t => 0 :: stepList 1 h t

private def iterStep : ℕ → List ℕ → List ℕ
  | 0, row => row
  | k + 1, row => iterStep k (stepRow row)

private def altSumList : Bool → List ℕ → ℕ
  | _, [] => 0
  | true, a :: t => (a + altSumList false t) % 512
  | false, a :: t => (511 * a + altSumList true t) % 512

private def altSum4 (acc : ℕ) : List ℕ → ℕ
  | [] => acc % 512
  | [a] => (acc + a) % 512
  | [a, b] => (acc + a + 511 * b) % 512
  | [a, b, c] => (acc + a + 511 * b + c) % 512
  | a :: b :: c :: d :: t => altSum4 ((acc + a + 511 * b + c + 511 * d) % 512) t

private def beq4 : List ℕ → List ℕ → Bool
  | [], [] => true
  | [a], [b] => Nat.beq a b
  | [a₁, a₂], [b₁, b₂] => Nat.beq a₁ b₁ && Nat.beq a₂ b₂
  | [a₁, a₂, a₃], [b₁, b₂, b₃] => Nat.beq a₁ b₁ && Nat.beq a₂ b₂ && Nat.beq a₃ b₃
  | a₁ :: a₂ :: a₃ :: a₄ :: t, b₁ :: b₂ :: b₃ :: b₄ :: u =>
    Nat.beq a₁ b₁ && Nat.beq a₂ b₂ && Nat.beq a₃ b₃ && Nat.beq a₄ b₄ && beq4 t u
  | _, _ => false

private lemma beq4_eq : ∀ l₁ l₂ : List ℕ, beq4 l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | [a], [b], h => by
    simp only [beq4] at h
    rw [Nat.eq_of_beq_eq_true h]
  | [a₁, a₂], [b₁, b₂], h => by
    simp only [beq4, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  | [a₁, a₂, a₃], [b₁, b₂, b₃], h => by
    simp only [beq4, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
  | a₁ :: a₂ :: a₃ :: a₄ :: t, b₁ :: b₂ :: b₃ :: b₄ :: u, h => by
    simp only [beq4, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1.1.1, Nat.eq_of_beq_eq_true h.1.1.1.2,
      Nat.eq_of_beq_eq_true h.1.1.2, Nat.eq_of_beq_eq_true h.1.2, beq4_eq t u h.2]
  | l₁, l₂, h => by
    rcases l₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, t⟩⟩⟩⟩ <;>
      rcases l₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, u⟩⟩⟩⟩ <;>
      simp_all [beq4]
    exact beq4_eq t u h.2

private lemma ss_gt : ∀ m k : ℕ, m < k → Nat.stirlingSecond m k = 0
  | 0, k, hk => by cases k <;> simp_all [Nat.stirlingSecond]
  | m + 1, 0, hk => by omega
  | m + 1, k + 1, hk => by
    simp only [Nat.stirlingSecond]
    rw [ss_gt m (k + 1) (by omega), ss_gt m k (by omega), Nat.mul_zero, Nat.zero_add]

private lemma ss_self : ∀ n : ℕ, Nat.stirlingSecond n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [Nat.stirlingSecond]
    rw [ss_gt n (n + 1) (Nat.lt_succ_self n), Nat.mul_zero, Nat.zero_add, ss_self n]

private lemma stepList_eq (n k m prev : ℕ) (hk : 1 ≤ k) (hm : k + m = n + 1)
    (hprev : prev % 512 = Nat.stirlingSecond n (k - 1) % 512) :
    stepList k prev ((List.range m).map fun j => Nat.stirlingSecond n (k + j) % 512) =
      (List.range (m + 1)).map fun j => Nat.stirlingSecond (n + 1) (k + j) % 512 := by
  induction m generalizing k prev with
  | zero =>
    have hkn : k = n + 1 := by omega
    subst hkn
    simp only [List.range_zero, List.map_nil, stepList, Nat.zero_add, List.range_one,
      List.map_cons, Nat.add_zero, List.cons.injEq, and_true]
    rw [hprev, Nat.add_sub_cancel, ss_self, ss_self]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons]
    have hhead : (k * (Nat.stirlingSecond n k % 512) + prev) % 512 =
        Nat.stirlingSecond (n + 1) k % 512 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_sub_one] at hprev
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hprev, ← Nat.mul_mod, ← Nat.add_mod]
      rfl
    have hshift :
        (List.map (fun j => Nat.stirlingSecond n (k + j) % 512) (List.map Nat.succ (List.range m))) =
          (List.range m).map fun j => Nat.stirlingSecond n ((k + 1) + j) % 512 := by
      rw [List.map_map]
      congr 1
      funext j
      simp only [Function.comp_def, Nat.succ_eq_add_one]
      rw [show k + (j + 1) = k + 1 + j from by omega]
    rw [Nat.add_zero, hshift, stepList, hhead]
    have htail := ih (k + 1) (Nat.stirlingSecond n k % 512) (by omega) (by omega) (by simp)
    rw [htail]
    symm
    rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    congr 1
    congr 1
    funext j
    simp only [Function.comp_def, Nat.succ_eq_add_one]
    rw [show k + (j + 1) = k + 1 + j from by omega]

private lemma step_comm : ∀ (a : ℕ) (row : List ℕ),
    iterStep a (stepRow row) = stepRow (iterStep a row)
  | 0, _ => rfl
  | a + 1, row => step_comm a (stepRow row)

private lemma iterStep_add : ∀ (a b : ℕ) (row : List ℕ),
    iterStep a (iterStep b row) = iterStep (a + b) row
  | 0, b, row => by simp [iterStep]
  | a + 1, b, row => by
    change iterStep a (stepRow (iterStep b row)) = iterStep (a + 1 + b) row
    rw [← step_comm b row, iterStep_add a b (stepRow row)]
    have h : a + 1 + b = a + b + 1 := by omega
    rw [h]
    rfl

private lemma iterStep_eq (n : ℕ) :
    iterStep n [1] = (List.range (n + 1)).map fun k => Nat.stirlingSecond n k % 512 := by
  have step_it : ∀ k : ℕ, iterStep (k + 1) [1] = stepRow (iterStep k [1]) := by
    intro k
    have h := iterStep_add 1 k [1]
    rw [Nat.add_comm] at h
    exact h.symm
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step_it n, ih, List.range_succ_eq_map, List.map_cons]
    have hshift :
        (List.map (fun k => Nat.stirlingSecond n k % 512) (List.map Nat.succ (List.range n))) =
          (List.range n).map fun j => Nat.stirlingSecond n (1 + j) % 512 := by
      rw [List.map_map]
      congr 1
      ext j
      simp [Nat.add_comm]
    rw [hshift, stepRow]
    have hst := stepList_eq n 1 n (Nat.stirlingSecond n 0 % 512) (le_refl 1) (by omega) (by simp)
    rw [hst]
    symm
    rw [List.range_succ_eq_map, List.map_cons]
    have h0 : Nat.stirlingSecond (n + 1) 0 % 512 = 0 := rfl
    rw [h0]
    congr 1
    rw [List.map_map]
    congr 1
    funext j
    simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_comm]

private lemma mod512_cast (k : ℕ) : ((k % 512 : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD 512] := by
  simp [Int.ModEq]

private lemma altSumList_modEq (n : ℕ) :
    ((altSumList true (iterStep n [1]) : ℕ) : ℤ) ≡ Bpm n [ZMOD 512] := by
  rw [iterStep_eq n]
  have hgen : ∀ (m k₀ : ℕ) (b : Bool),
      ((if b then (1 : ℤ) else -1) ≡ (-1 : ℤ) ^ k₀ [ZMOD 512]) →
      ((altSumList b ((List.range m).map fun j => Nat.stirlingSecond n (k₀ + j) % 512) : ℕ) : ℤ) ≡
        ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (k₀ + j) * (Nat.stirlingSecond n (k₀ + j) : ℤ) [ZMOD 512] := by
    intro m
    induction m with
    | zero =>
      intro k₀ b _
      simp [altSumList, Int.ModEq]
    | succ m ih =>
      intro k₀ b hb
      rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero]
      have hshift :
          (List.map (fun j => Nat.stirlingSecond n (k₀ + j) % 512) (List.map Nat.succ (List.range m))) =
            (List.range m).map fun j => Nat.stirlingSecond n ((k₀ + 1) + j) % 512 := by
        rw [List.map_map]
        congr 1
        funext j
        simp only [Function.comp_def, Nat.succ_eq_add_one]
        rw [show k₀ + (j + 1) = k₀ + 1 + j from by omega]
      rw [hshift]
      have hb_next : (if !b then (1 : ℤ) else -1) ≡ (-1 : ℤ) ^ (k₀ + 1) [ZMOD 512] := by
        have hneg : (if !b then (1 : ℤ) else -1) = - (if b then (1 : ℤ) else -1) := by
          cases b <;> rfl
        rw [hneg, pow_succ]
        simpa [mul_comm] using hb.neg
      have htail := ih (k₀ + 1) (!b) hb_next
      have hsum :
          ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (k₀ + j) * (Nat.stirlingSecond n (k₀ + j) : ℤ) =
            (-1 : ℤ) ^ k₀ * (Nat.stirlingSecond n k₀ : ℤ) +
              ∑ j ∈ Finset.range m, (-1 : ℤ) ^ ((k₀ + 1) + j) * (Nat.stirlingSecond n ((k₀ + 1) + j) : ℤ) := by
        rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ (k₀ + j) * (Nat.stirlingSecond n (k₀ + j) : ℤ)) m,
          Nat.add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring_nf
      rw [hsum]
      cases b with
      | true =>
        simp only [altSumList]
        have hmod : (((Nat.stirlingSecond n k₀ % 512 : ℕ) : ℤ)) ≡ (Nat.stirlingSecond n k₀ : ℤ) [ZMOD 512] :=
          mod512_cast _
        have h1 : (1 : ℤ) ≡ (-1 : ℤ) ^ k₀ [ZMOD 512] := by simpa using hb
        have hc : ((Nat.stirlingSecond n k₀ % 512 : ℕ) : ℤ) ≡
            (-1 : ℤ) ^ k₀ * (Nat.stirlingSecond n k₀ : ℤ) [ZMOD 512] := by
          simpa using h1.mul hmod
        have hwrap := mod512_cast (Nat.stirlingSecond n k₀ % 512 + altSumList false
          ((List.range m).map fun j => Nat.stirlingSecond n ((k₀ + 1) + j) % 512))
        rw [Nat.cast_add] at hwrap
        exact hwrap.trans (hc.add htail)
      | false =>
        simp only [altSumList]
        have hmod : (((Nat.stirlingSecond n k₀ % 512 : ℕ) : ℤ)) ≡ (Nat.stirlingSecond n k₀ : ℤ) [ZMOD 512] :=
          mod512_cast _
        have hneg1 : (511 : ℤ) ≡ (-1 : ℤ) [ZMOD 512] := by decide
        have hb0 : (-1 : ℤ) ≡ (-1 : ℤ) ^ k₀ [ZMOD 512] := by simpa using hb
        have hc : (511 : ℤ) * ((Nat.stirlingSecond n k₀ % 512 : ℕ) : ℤ) ≡
            (-1 : ℤ) ^ k₀ * (Nat.stirlingSecond n k₀ : ℤ) [ZMOD 512] :=
          (hneg1.trans hb0).mul hmod
        have hwrap := mod512_cast (511 * (Nat.stirlingSecond n k₀ % 512) + altSumList true
          ((List.range m).map fun j => Nat.stirlingSecond n ((k₀ + 1) + j) % 512))
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hwrap
        exact hwrap.trans (hc.add htail)
  simpa [Bpm, Nat.zero_add] using hgen (n + 1) 0 true (Int.ModEq.refl 1)

private lemma altSum4_modEq : ∀ (l : List ℕ) (acc : ℕ),
    ((altSum4 acc l : ℕ) : ℤ) ≡ (acc : ℤ) + (altSumList true l : ℤ) [ZMOD 512]
  | [], acc => by
    simpa [altSum4, altSumList] using mod512_cast acc
  | [a], acc => by
    simp only [altSum4, altSumList, Nat.add_zero]
    have hm := mod512_cast (acc + a)
    rw [Nat.cast_add] at hm
    exact hm.trans ((Int.ModEq.refl (acc : ℤ)).add (mod512_cast a).symm)
  | [a, b], acc => by
    simp only [altSum4, altSumList, Nat.add_zero]
    have hl : (( (acc + a + 511 * b) % 512 : ℕ) : ℤ) ≡
        (acc : ℤ) + (a : ℤ) + 511 * (b : ℤ) [ZMOD 512] := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using mod512_cast (acc + a + 511 * b)
    have hr : (acc : ℤ) + (((a + (511 * b) % 512) % 512 : ℕ) : ℤ) ≡
        (acc : ℤ) + (a : ℤ) + 511 * (b : ℤ) [ZMOD 512] := by
      have h1 : (((511 * b) % 512 : ℕ) : ℤ) ≡ 511 * (b : ℤ) [ZMOD 512] := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using mod512_cast (511 * b)
      have h2 := ((Int.ModEq.refl (a : ℤ)).add h1)
      have h3 : (((a + (511 * b) % 512) % 512 : ℕ) : ℤ) ≡ (a : ℤ) + 511 * (b : ℤ) [ZMOD 512] := by
        have hm := mod512_cast (a + (511 * b) % 512)
        rw [Nat.cast_add] at hm
        exact hm.trans h2
      have h4 := (Int.ModEq.refl (acc : ℤ)).add h3
      simpa [add_assoc] using h4
    exact hl.trans hr.symm
  | [a, b, c], acc => by
    simp only [altSum4, altSumList, Nat.add_zero]
    have hl : (((acc + a + 511 * b + c) % 512 : ℕ) : ℤ) ≡
        (acc : ℤ) + (a : ℤ) + 511 * (b : ℤ) + (c : ℤ) [ZMOD 512] := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using mod512_cast (acc + a + 511 * b + c)
    have hc1 : (((511 * b + c % 512) % 512 : ℕ) : ℤ) ≡ 511 * (b : ℤ) + (c : ℤ) [ZMOD 512] := by
      have h := mod512_cast (511 * b + c % 512)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h.trans ((Int.ModEq.refl _).add (mod512_cast c))
    have ha1 : (((a + (511 * b + c % 512) % 512) % 512 : ℕ) : ℤ) ≡
        (a : ℤ) + (511 * (b : ℤ) + (c : ℤ)) [ZMOD 512] := by
      have h := mod512_cast (a + (511 * b + c % 512) % 512)
      rw [Nat.cast_add] at h
      exact h.trans ((Int.ModEq.refl _).add hc1)
    have hr : (acc : ℤ) + (((a + (511 * b + c % 512) % 512) % 512 : ℕ) : ℤ) ≡
        (acc : ℤ) + (a : ℤ) + 511 * (b : ℤ) + (c : ℤ) [ZMOD 512] := by
      simpa [add_assoc] using (Int.ModEq.refl (acc : ℤ)).add ha1
    exact hl.trans hr.symm
  | a :: b :: c :: d :: t, acc => by
    simp only [altSum4, altSumList]
    have ih := altSum4_modEq t ((acc + a + 511 * b + c + 511 * d) % 512)
    have hstep : (((acc + a + 511 * b + c + 511 * d) % 512 : ℕ) : ℤ) + (altSumList true t : ℤ) ≡
        (acc : ℤ) + (a : ℤ) + 511 * (b : ℤ) + (c : ℤ) + 511 * (d : ℤ) + (altSumList true t : ℤ) [ZMOD 512] := by
      have hm := mod512_cast (acc + a + 511 * b + c + 511 * d)
      push_cast at hm
      exact hm.add_right _
    have hl := ih.trans hstep
    have hd1 : (((511 * d + altSumList true t) % 512 : ℕ) : ℤ) ≡
        511 * (d : ℤ) + (altSumList true t : ℤ) [ZMOD 512] := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using mod512_cast (511 * d + altSumList true t)
    have hc1 : (((c + (511 * d + altSumList true t) % 512) % 512 : ℕ) : ℤ) ≡
        (c : ℤ) + (511 * (d : ℤ) + (altSumList true t : ℤ)) [ZMOD 512] := by
      have hm := mod512_cast (c + (511 * d + altSumList true t) % 512)
      rw [Nat.cast_add] at hm
      exact hm.trans ((Int.ModEq.refl _).add hd1)
    have hb1 : (((511 * b + (c + (511 * d + altSumList true t) % 512) % 512) % 512 : ℕ) : ℤ) ≡
        511 * (b : ℤ) + ((c : ℤ) + (511 * (d : ℤ) + (altSumList true t : ℤ))) [ZMOD 512] := by
      have hm := mod512_cast (511 * b + (c + (511 * d + altSumList true t) % 512) % 512)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hm
      exact hm.trans ((Int.ModEq.refl _).add hc1)
    have ha1 : (((a + (511 * b + (c + (511 * d + altSumList true t) % 512) % 512) % 512) % 512 : ℕ) : ℤ) ≡
        (a : ℤ) + (511 * (b : ℤ) + ((c : ℤ) + (511 * (d : ℤ) + (altSumList true t : ℤ)))) [ZMOD 512] := by
      have hm := mod512_cast (a + (511 * b + (c + (511 * d + altSumList true t) % 512) % 512) % 512)
      rw [Nat.cast_add] at hm
      exact hm.trans ((Int.ModEq.refl _).add hb1)
    have hr : (acc : ℤ) +
        (((a + (511 * b + (c + (511 * d + altSumList true t) % 512) % 512) % 512) % 512 : ℕ) : ℤ) ≡
        (acc : ℤ) + (a : ℤ) + 511 * (b : ℤ) + (c : ℤ) + 511 * (d : ℤ) + (altSumList true t : ℤ) [ZMOD 512] := by
      simpa [add_assoc] using (Int.ModEq.refl (acc : ℤ)).add ha1
    exact hl.trans hr.symm

private def r24 : List ℕ := [
  0, 1, 511, 38, 133, 82, 306, 380, 377, 180, 172, 328, 372, 464, 296, 424, 19, 275,
  5, 354, 235, 78, 110, 276, 1]

private def r38 : List ℕ := [
  0, 1, 511, 58, 113, 303, 433, 368, 460, 156, 214, 102, 293, 365, 183, 480, 12, 345,
  179, 38, 115, 465, 199, 256, 0, 308, 352, 68, 422, 414, 106, 384, 88, 45, 59, 26,
  505, 191, 1]

private def r62 : List ℕ := [
  0, 1, 511, 138, 33, 451, 141, 352, 344, 46, 300, 90, 179, 351, 141, 64, 168, 326,
  402, 276, 250, 70, 218, 368, 228, 472, 302, 346, 191, 287, 485, 256, 240, 282, 86, 52,
  386, 118, 202, 256, 384, 364, 32, 444, 178, 234, 126, 384, 464, 196, 428, 408, 492, 52,
  220, 464, 188, 476, 490, 306, 251, 355, 1]

private def r86 : List ℕ := [
  0, 1, 511, 218, 465, 215, 233, 80, 356, 464, 370, 238, 465, 369, 323, 288, 148, 167,
  509, 10, 373, 239, 185, 256, 448, 112, 288, 400, 216, 504, 40, 0, 416, 172, 212, 440,
  332, 404, 188, 368, 156, 500, 150, 222, 1, 25, 203, 224, 420, 89, 11, 510, 55, 157,
  107, 0, 0, 360, 192, 8, 172, 476, 372, 0, 16, 375, 505, 454, 271, 409, 39, 80,
  452, 248, 466, 342, 397, 93, 487, 32, 100, 183, 349, 154, 301, 71, 1]

private def r110 : List ℕ := [
  0, 1, 511, 298, 385, 107, 197, 64, 496, 386, 424, 290, 383, 483, 409, 128, 144, 92,
  148, 264, 68, 156, 212, 368, 484, 212, 382, 278, 505, 497, 75, 128, 232, 207, 377, 158,
  507, 177, 143, 480, 408, 270, 316, 394, 67, 95, 125, 256, 480, 152, 136, 16, 264, 248,
  264, 192, 400, 64, 344, 40, 188, 124, 84, 0, 160, 286, 130, 268, 14, 378, 486, 256,
  128, 316, 416, 12, 122, 178, 246, 256, 288, 344, 456, 272, 360, 408, 24, 208, 492, 500,
  170, 42, 343, 303, 373, 128, 312, 495, 425, 110, 83, 329, 471, 416, 72, 78, 372, 402,
  399, 363, 1]

private def r134 : List ℕ := [
  0, 1, 511, 378, 305, 127, 33, 304, 252, 324, 462, 502, 189, 245, 79, 96, 348, 69,
  247, 14, 199, 285, 155, 128, 160, 92, 272, 284, 170, 210, 358, 128, 200, 383, 505, 126,
  323, 21, 331, 224, 312, 496, 460, 68, 350, 190, 186, 448, 72, 290, 70, 380, 14, 202,
  454, 384, 160, 40, 368, 152, 260, 500, 124, 0, 400, 471, 313, 70, 415, 33, 143, 352,
  120, 56, 380, 124, 274, 162, 390, 192, 24, 394, 398, 188, 126, 426, 390, 0, 0, 472,
  320, 440, 468, 228, 268, 256, 16, 26, 86, 468, 34, 334, 178, 64, 144, 448, 168, 344,
  404, 148, 316, 128, 176, 124, 372, 328, 452, 460, 404, 256, 320, 368, 480, 208, 120, 280,
  264, 0, 480, 305, 15, 346, 289, 207, 1]

private def r158 : List ℕ := [
  0, 1, 511, 458, 225, 275, 253, 288, 136, 278, 484, 106, 139, 231, 37, 192, 440, 322,
  454, 284, 350, 322, 126, 496, 324, 480, 286, 466, 499, 99, 145, 0, 192, 200, 504, 400,
  232, 504, 264, 0, 128, 304, 192, 48, 296, 8, 280, 0, 192, 176, 144, 32, 368, 16,
  448, 368, 180, 508, 414, 510, 365, 181, 263, 0, 496, 293, 11, 418, 269, 455, 425, 96,
  88, 398, 12, 26, 35, 239, 285, 192, 280, 2, 486, 508, 174, 402, 14, 80, 12, 472,
  394, 158, 325, 453, 199, 0, 160, 404, 12, 232, 388, 364, 148, 0, 256, 56, 320, 88,
  52, 484, 428, 256, 96, 216, 328, 400, 136, 312, 232, 288, 88, 440, 4, 180, 398, 222,
  458, 0, 480, 325, 27, 338, 53, 175, 481, 288, 136, 46, 356, 482, 47, 251, 353, 448,
  408, 378, 302, 492, 70, 26, 486, 368, 292, 240, 14, 306, 227, 115, 1]

private def r182 : List ℕ := [
  0, 1, 511, 26, 145, 39, 345, 16, 148, 248, 490, 382, 489, 505, 475, 416, 100, 307,
  161, 50, 361, 219, 493, 384, 288, 440, 368, 104, 348, 108, 228, 256, 464, 198, 266, 428,
  446, 194, 430, 208, 116, 356, 306, 338, 199, 127, 125, 416, 268, 163, 265, 490, 253, 303,
  41, 0, 256, 224, 128, 224, 208, 272, 432, 0, 192, 468, 364, 200, 500, 300, 468, 448,
  176, 0, 280, 168, 76, 76, 420, 384, 432, 276, 92, 184, 348, 468, 396, 0, 384, 480,
  64, 32, 304, 368, 208, 0, 320, 232, 504, 48, 344, 264, 328, 112, 508, 356, 502, 430,
  393, 65, 227, 480, 468, 281, 507, 302, 63, 181, 435, 0, 0, 208, 384, 16, 216, 56,
  360, 0, 416, 203, 149, 510, 395, 253, 387, 240, 492, 440, 118, 146, 47, 191, 141, 96,
  188, 285, 239, 462, 55, 37, 339, 128, 480, 424, 16, 504, 180, 228, 396, 256, 496, 154,
  150, 404, 482, 158, 210, 336, 340, 148, 194, 50, 183, 15, 237, 160, 140, 27, 337, 90,
  469, 87, 1]

private def r206 : List ℕ := [
  0, 1, 511, 106, 65, 443, 309, 0, 288, 234, 480, 50, 471, 107, 49, 256, 32, 248,
  40, 336, 328, 184, 344, 240, 388, 444, 78, 270, 237, 181, 375, 384, 120, 421, 179, 330,
  169, 331, 437, 480, 472, 194, 444, 206, 273, 373, 511, 384, 400, 212, 412, 312, 412, 292,
  28, 352, 328, 304, 428, 228, 342, 470, 434, 0, 176, 145, 287, 122, 409, 435, 93, 320,
  176, 458, 8, 106, 491, 255, 397, 0, 448, 464, 112, 96, 48, 80, 112, 448, 144, 272,
  184, 88, 164, 4, 108, 0, 480, 28, 68, 120, 172, 4, 380, 384, 224, 472, 176, 392,
  284, 76, 484, 0, 64, 144, 304, 352, 176, 336, 176, 128, 352, 0, 400, 496, 360, 232,
  248, 0, 64, 54, 10, 412, 278, 210, 334, 256, 128, 348, 160, 300, 74, 130, 422, 0,
  64, 368, 144, 480, 16, 304, 448, 464, 268, 228, 74, 442, 447, 375, 109, 128, 488, 371,
  405, 390, 511, 205, 243, 160, 72, 430, 148, 274, 223, 219, 177, 128, 176, 348, 244, 360,
  52, 396, 180, 416, 120, 48, 52, 28, 362, 170, 78, 0, 208, 221, 499, 402, 277, 359,
  169, 192, 272, 66, 184, 18, 247, 123, 1]

private def r230 : List ℕ := [
  0, 1, 511, 186, 497, 463, 145, 240, 44, 236, 454, 390, 341, 125, 487, 224, 428, 113,
  507, 118, 91, 169, 47, 0, 448, 324, 128, 244, 302, 262, 354, 384, 184, 417, 103, 130,
  413, 283, 229, 448, 240, 448, 88, 296, 492, 236, 452, 384, 272, 420, 44, 440, 252, 244,
  300, 256, 320, 176, 224, 16, 216, 504, 424, 0, 224, 306, 462, 404, 50, 462, 386, 208,
  228, 396, 306, 26, 75, 371, 329, 160, 308, 507, 345, 258, 145, 363, 253, 128, 160, 28,
  144, 476, 426, 18, 358, 384, 488, 9, 335, 354, 253, 491, 309, 384, 480, 64, 304, 400,
  184, 312, 168, 256, 416, 200, 344, 240, 312, 40, 280, 0, 384, 480, 320, 288, 304, 112,
  208, 0, 448, 114, 78, 148, 242, 462, 306, 288, 104, 136, 404, 180, 54, 38, 274, 64,
  168, 494, 186, 180, 218, 158, 434, 0, 0, 120, 64, 472, 196, 276, 156, 256, 16, 374,
  250, 300, 190, 338, 46, 384, 352, 256, 112, 16, 504, 248, 232, 256, 416, 360, 440, 48,
  88, 8, 312, 0, 128, 480, 448, 160, 368, 176, 400, 0, 192, 508, 100, 312, 44, 500,
  316, 80, 4, 380, 34, 346, 139, 83, 169, 416, 244, 307, 417, 434, 201, 307, 437, 384,
  96, 220, 304, 252, 410, 130, 438, 384, 40, 501, 35, 410, 329, 223, 1]

private def r254 : List ℕ := [
  0, 1, 511, 266, 417, 99, 365, 224, 440, 254, 412, 122, 355, 111, 445, 320, 456, 126,
  186, 420, 258, 382, 226, 112, 292, 296, 334, 74, 295, 295, 445, 256, 16, 262, 394, 12,
  158, 170, 278, 0, 320, 180, 320, 132, 174, 310, 482, 128, 368, 76, 4, 456, 388, 348,
  436, 16, 364, 380, 498, 266, 447, 423, 493, 0, 160, 110, 178, 236, 350, 442, 102, 192,
  176, 228, 216, 348, 434, 218, 366, 384, 368, 52, 220, 280, 108, 212, 44, 96, 40, 416,
  12, 180, 478, 126, 330, 0, 352, 364, 500, 280, 508, 212, 44, 256, 192, 40, 416, 424,
  332, 220, 148, 256, 480, 504, 296, 208, 264, 184, 376, 208, 220, 388, 234, 186, 183, 431,
  165, 0, 448, 138, 54, 292, 234, 382, 290, 448, 496, 108, 120, 228, 398, 6, 242, 128,
  208, 204, 356, 296, 244, 396, 436, 224, 72, 368, 348, 116, 94, 414, 106, 0, 416, 300,
  372, 216, 156, 244, 396, 0, 256, 40, 448, 392, 156, 300, 260, 256, 480, 280, 136, 400,
  392, 312, 424, 96, 392, 8, 236, 412, 458, 122, 62, 0, 320, 148, 428, 264, 116, 156,
  292, 128, 416, 88, 464, 104, 396, 124, 436, 256, 160, 248, 360, 16, 72, 56, 200, 320,
  176, 384, 232, 344, 228, 292, 460, 0, 64, 104, 472, 336, 200, 408, 104, 0, 384, 304,
  64, 176, 360, 328, 472, 0, 320, 272, 48, 224, 272, 240, 192, 272, 460, 196, 114, 50,
  459, 387, 1]

private def r278 : List ℕ := [
  0, 1, 511, 346, 337, 375, 457, 464, 452, 288, 354, 14, 257, 129, 115, 32, 308, 255,
  5, 218, 157, 263, 225, 0, 256, 448, 128, 64, 96, 224, 416, 0, 384, 48, 368, 64,
  192, 416, 240, 48, 332, 116, 206, 230, 381, 149, 319, 96, 372, 365, 263, 86, 131, 449,
  487, 0, 128, 312, 0, 344, 228, 372, 252, 0, 48, 197, 395, 402, 13, 395, 181, 240,
  332, 472, 182, 114, 239, 511, 493, 96, 236, 405, 39, 430, 311, 69, 275, 256, 64, 368,
  480, 464, 184, 472, 456, 0, 288, 372, 300, 488, 484, 28, 388, 352, 24, 88, 380, 28,
  498, 66, 6, 192, 8, 138, 62, 108, 6, 290, 110, 0, 384, 336, 448, 80, 312, 152,
  392, 0, 160, 179, 429, 78, 179, 197, 123, 304, 444, 336, 510, 450, 55, 215, 469, 480,
  236, 113, 363, 358, 419, 89, 511, 0, 128, 32, 448, 480, 464, 400, 48, 0, 192, 8,
  120, 208, 392, 312, 232, 352, 344, 392, 444, 460, 58, 298, 254, 192, 104, 10, 478, 396,
  310, 210, 382, 0, 0, 432, 128, 112, 360, 8, 88, 0, 480, 294, 506, 124, 54, 90,
  38, 160, 264, 432, 164, 108, 250, 26, 110, 64, 392, 142, 346, 52, 282, 462, 66, 0,
  128, 480, 192, 416, 368, 432, 400, 0, 64, 264, 312, 16, 360, 152, 40, 320, 336, 16,
  72, 72, 92, 60, 308, 128, 496, 204, 164, 232, 84, 348, 388, 0, 256, 224, 384, 480,
  80, 144, 48, 0, 448, 249, 327, 202, 41, 31, 33, 464, 68, 320, 354, 174, 369, 177,
  131, 32, 116, 319, 389, 282, 381, 103, 1]

private def r302 : List ℕ := [
  0, 1, 511, 426, 257, 267, 421, 448, 80, 338, 280, 322, 303, 243, 201, 384, 176, 212,
  124, 24, 396, 20, 156, 112, 164, 228, 94, 262, 225, 505, 35, 128, 392, 395, 349, 22,
  295, 277, 171, 224, 88, 502, 92, 114, 431, 219, 113, 0, 384, 480, 160, 320, 160, 352,
  160, 256, 64, 0, 96, 160, 240, 496, 336, 0, 128, 88, 40, 240, 280, 136, 248, 0,
  256, 48, 256, 496, 8, 360, 440, 0, 384, 288, 160, 128, 288, 416, 176, 368, 4, 492,
  286, 46, 13, 437, 151, 384, 200, 241, 503, 82, 461, 439, 425, 224, 344, 2, 220, 46,
  209, 341, 319, 256, 480, 376, 168, 464, 360, 280, 360, 64, 48, 96, 136, 280, 356, 484,
  76, 0, 352, 17, 335, 298, 417, 75, 421, 64, 112, 498, 488, 402, 231, 363, 369, 384,
  368, 4, 268, 184, 156, 388, 204, 464, 12, 124, 298, 274, 259, 107, 425, 384, 472, 229,
  147, 42, 89, 203, 181, 416, 200, 362, 244, 286, 361, 125, 215, 0, 320, 16, 176, 352,
  176, 336, 176, 128, 96, 128, 400, 112, 424, 40, 440, 0, 192, 108, 84, 376, 140, 196,
  508, 0, 256, 152, 64, 440, 164, 84, 188, 0, 448, 336, 368, 224, 48, 208, 16, 288,
  120, 392, 196, 132, 374, 230, 194, 256, 368, 502, 58, 204, 318, 474, 486, 64, 80, 428,
  456, 148, 486, 318, 186, 0, 448, 112, 464, 160, 80, 176, 80, 128, 224, 320, 208, 240,
  232, 232, 248, 0, 448, 61, 387, 66, 477, 63, 49, 448, 80, 394, 472, 154, 259, 439,
  469, 384, 368, 228, 172, 248, 124, 420, 268, 496, 452, 36, 14, 22, 249, 273, 299, 128,
  456, 139, 157, 342, 391, 373, 459, 480, 280, 246, 60, 402, 351, 395, 1]

private def r326 : List ℕ := [
  0, 1, 511, 506, 177, 287, 257, 176, 348, 404, 190, 278, 237, 5, 383, 352, 252, 477,
  447, 350, 303, 117, 387, 384, 352, 492, 432, 460, 306, 58, 94, 128, 40, 403, 133, 38,
  7, 465, 207, 160, 40, 240, 36, 428, 298, 266, 158, 320, 344, 454, 114, 52, 138, 446,
  242, 128, 224, 152, 464, 488, 444, 76, 68, 0, 496, 113, 447, 74, 201, 215, 409, 384,
  352, 480, 432, 304, 168, 232, 312, 256, 480, 328, 152, 432, 88, 456, 504, 0, 0, 96,
  0, 224, 80, 144, 304, 0, 64, 424, 24, 464, 200, 504, 8, 256, 192, 0, 480, 288,
  112, 112, 336, 0, 64, 208, 112, 352, 48, 144, 496, 0, 256, 64, 128, 192, 32, 416,
  480, 0, 128, 92, 260, 376, 204, 276, 124, 496, 300, 308, 134, 174, 417, 249, 91, 480,
  300, 217, 435, 422, 371, 321, 23, 128, 160, 284, 272, 476, 138, 178, 134, 128, 136, 27,
  413, 150, 127, 313, 423, 416, 488, 16, 324, 300, 170, 330, 478, 320, 472, 278, 34, 84,
  218, 110, 322, 128, 96, 408, 16, 168, 348, 492, 292, 0, 368, 403, 221, 62, 491, 21,
  315, 192, 112, 112, 56, 440, 324, 100, 364, 384, 48, 116, 444, 312, 92, 116, 492, 0,
  0, 112, 128, 304, 328, 488, 376, 0, 416, 436, 428, 296, 388, 348, 164, 384, 96, 384,
  112, 144, 56, 56, 424, 256, 32, 296, 120, 48, 216, 392, 184, 0, 384, 32, 64, 352,
  144, 336, 112, 0, 64, 143, 113, 294, 287, 17, 175, 112, 396, 132, 342, 494, 417, 217,
  59, 224, 364, 225, 43, 374, 379, 441, 287, 384, 96, 156, 432, 188, 26, 322, 54, 128,
  72, 503, 257, 174, 123, 445, 227, 32, 8, 112, 84, 124, 66, 34, 230, 64, 504, 270,
  330, 36, 66, 486, 10, 128, 96, 312, 272, 200, 396, 476, 372, 0, 304, 121, 119, 218,
  113, 239, 1]

private theorem eq_r24 : iterStep 24 [1] = r24 := beq4_eq _ _ rfl
private theorem eq_r38 : iterStep 38 [1] = r38 := by
  have h : iterStep 14 r24 = r38 := beq4_eq _ _ rfl
  rw [← eq_r24, iterStep_add] at h
  exact h
private theorem eq_r62 : iterStep 62 [1] = r62 := by
  have h : iterStep 24 r38 = r62 := beq4_eq _ _ rfl
  rw [← eq_r38, iterStep_add] at h
  exact h
private theorem eq_r86 : iterStep 86 [1] = r86 := by
  have h : iterStep 24 r62 = r86 := beq4_eq _ _ rfl
  rw [← eq_r62, iterStep_add] at h
  exact h
private theorem eq_r110 : iterStep 110 [1] = r110 := by
  have h : iterStep 24 r86 = r110 := beq4_eq _ _ rfl
  rw [← eq_r86, iterStep_add] at h
  exact h
private theorem eq_r134 : iterStep 134 [1] = r134 := by
  have h : iterStep 24 r110 = r134 := beq4_eq _ _ rfl
  rw [← eq_r110, iterStep_add] at h
  exact h
private theorem eq_r158 : iterStep 158 [1] = r158 := by
  have h : iterStep 24 r134 = r158 := beq4_eq _ _ rfl
  rw [← eq_r134, iterStep_add] at h
  exact h
private theorem eq_r182 : iterStep 182 [1] = r182 := by
  have h : iterStep 24 r158 = r182 := beq4_eq _ _ rfl
  rw [← eq_r158, iterStep_add] at h
  exact h
private theorem eq_r206 : iterStep 206 [1] = r206 := by
  have h : iterStep 24 r182 = r206 := beq4_eq _ _ rfl
  rw [← eq_r182, iterStep_add] at h
  exact h
private theorem eq_r230 : iterStep 230 [1] = r230 := by
  have h : iterStep 24 r206 = r230 := beq4_eq _ _ rfl
  rw [← eq_r206, iterStep_add] at h
  exact h
private theorem eq_r254 : iterStep 254 [1] = r254 := by
  have h : iterStep 24 r230 = r254 := beq4_eq _ _ rfl
  rw [← eq_r230, iterStep_add] at h
  exact h
private theorem eq_r278 : iterStep 278 [1] = r278 := by
  have h : iterStep 24 r254 = r278 := beq4_eq _ _ rfl
  rw [← eq_r254, iterStep_add] at h
  exact h
private theorem eq_r302 : iterStep 302 [1] = r302 := by
  have h : iterStep 24 r278 = r302 := beq4_eq _ _ rfl
  rw [← eq_r278, iterStep_add] at h
  exact h
private theorem eq_r326 : iterStep 326 [1] = r326 := by
  have h : iterStep 24 r302 = r326 := beq4_eq _ _ rfl
  rw [← eq_r302, iterStep_add] at h
  exact h

private lemma mod_of_row (n : ℕ) (r : List ℕ) (val : ℕ)
    (hrow : iterStep n [1] = r) (hval : altSum4 0 r = val) :
    (val : ℤ) ≡ Bpm n [ZMOD 512] := by
  have h1 : ((altSum4 0 r : ℕ) : ℤ) ≡ (altSumList true r : ℤ) [ZMOD 512] := by
    simpa using altSum4_modEq r 0
  rw [hval, ← hrow] at h1
  exact h1.trans (altSumList_modEq n)

private theorem mod_38 : (384 : ℤ) ≡ Bpm 38 [ZMOD 512] := mod_of_row 38 r38 384 eq_r38 rfl
private theorem mod_62 : (288 : ℤ) ≡ Bpm 62 [ZMOD 512] := mod_of_row 62 r62 288 eq_r62 rfl
private theorem mod_86 : (320 : ℤ) ≡ Bpm 86 [ZMOD 512] := mod_of_row 86 r86 320 eq_r86 rfl
private theorem mod_110 : (480 : ℤ) ≡ Bpm 110 [ZMOD 512] := mod_of_row 110 r110 480 eq_r110 rfl
private theorem mod_134 : (256 : ℤ) ≡ Bpm 134 [ZMOD 512] := mod_of_row 134 r134 256 eq_r134 rfl
private theorem mod_158 : (160 : ℤ) ≡ Bpm 158 [ZMOD 512] := mod_of_row 158 r158 160 eq_r158 rfl
private theorem mod_182 : (192 : ℤ) ≡ Bpm 182 [ZMOD 512] := mod_of_row 182 r182 192 eq_r182 rfl
private theorem mod_326 : (0 : ℤ) ≡ Bpm 326 [ZMOD 512] := mod_of_row 326 r326 0 eq_r326 rfl

private lemma padicValInt_of_modEq {x : ℤ} {r v : ℕ}
    (hmod : (r : ℤ) ≡ x [ZMOD 512]) (hr0 : 0 < r) (hrlt : r < 512)
    (hv9 : v + 1 ≤ 9) (hdvd : 2 ^ v ∣ r) (hndvd : ¬ 2 ^ (v + 1) ∣ r) :
    padicValInt 2 x = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx_ne : x ≠ 0 := by
    intro hx0
    subst hx0
    have h512 : (512 : ℤ) ∣ (r : ℤ) := by simpa [Int.modEq_zero_iff_dvd] using hmod
    have h512n : 512 ∣ r := Int.natCast_dvd_natCast.mp h512
    have := Nat.le_of_dvd hr0 h512n
    omega
  have hx_nat_ne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx_ne
  have hdvd_diff : (512 : ℤ) ∣ (r : ℤ) - x := Int.modEq_iff_dvd.mp hmod.symm
  have hdvd_x : (2 ^ v : ℕ) ∣ x.natAbs := by
    have hpow512 : (2 ^ v : ℤ) ∣ 512 := by
      have : (2 ^ v : ℕ) ∣ 2 ^ 9 := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    have hsub : (2 ^ v : ℤ) ∣ (r : ℤ) - x := hpow512.trans hdvd_diff
    have hrZ : (2 ^ v : ℤ) ∣ (r : ℤ) := by exact_mod_cast hdvd
    have hxZ : (2 ^ v : ℤ) ∣ x := by
      have := Int.dvd_sub hrZ hsub
      simpa using this
    exact Int.natCast_dvd.mp hxZ
  have hndvd_x : ¬ (2 ^ (v + 1) : ℕ) ∣ x.natAbs := by
    intro hdx
    have hpow512 : (2 ^ (v + 1) : ℤ) ∣ 512 := by
      have : (2 ^ (v + 1) : ℕ) ∣ 2 ^ 9 := Nat.pow_dvd_pow 2 hv9
      exact_mod_cast this
    have hsub : (2 ^ (v + 1) : ℤ) ∣ (r : ℤ) - x := hpow512.trans hdvd_diff
    have hxZ : (2 ^ (v + 1) : ℤ) ∣ x := Int.natCast_dvd.mpr hdx
    have hrZ : (2 ^ (v + 1) : ℤ) ∣ (r : ℤ) := by
      have := Int.dvd_add hsub hxZ
      simpa using this
    exact hndvd (Int.natCast_dvd_natCast.mp hrZ)
  change padicValNat 2 x.natAbs = v
  have hle1 : v ≤ padicValNat 2 x.natAbs := (padicValNat_dvd_iff_le hx_nat_ne).mp hdvd_x
  have hlt2 : ¬ v + 1 ≤ padicValNat 2 x.natAbs := by
    intro hle
    exact hndvd_x ((padicValNat_dvd_iff_le hx_nat_ne).mpr hle)
  omega

end MO334850Proof

/-- Proof of `OMA.S_mo_334850.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  open MO334850Proof in
  have hv38 : padicValInt 2 (OMA.S_mo_334850.Bpm 38) = 7 :=
    padicValInt_of_modEq mod_38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv62 : padicValInt 2 (OMA.S_mo_334850.Bpm 62) = 5 :=
    padicValInt_of_modEq mod_62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv86 : padicValInt 2 (OMA.S_mo_334850.Bpm 86) = 6 :=
    padicValInt_of_modEq mod_86 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv110 : padicValInt 2 (OMA.S_mo_334850.Bpm 110) = 5 :=
    padicValInt_of_modEq mod_110 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv134 : padicValInt 2 (OMA.S_mo_334850.Bpm 134) = 8 :=
    padicValInt_of_modEq mod_134 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv158 : padicValInt 2 (OMA.S_mo_334850.Bpm 158) = 5 :=
    padicValInt_of_modEq mod_158 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv182 : padicValInt 2 (OMA.S_mo_334850.Bpm 182) = 6 :=
    padicValInt_of_modEq mod_182 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, by simp, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      omega
    · have h1 := mod_86.symm.of_dvd (by norm_num : (2 ^ 7 : ℤ) ∣ 512)
      have h2 := mod_38.symm.of_dvd (by norm_num : (2 ^ 7 : ℤ) ∣ 512)
      have h3 : (320 : ℤ) ≡ 384 + 2 ^ 6 [ZMOD 2 ^ 7] := by decide
      exact h1.trans (h3.trans (h2.symm.add_right _))
  · refine ⟨1, by simp, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · simp [hv62, hv38]
      · simp [hv86, hv38]
    · have h1 := mod_134.symm.of_dvd (by norm_num : (2 ^ 8 : ℤ) ∣ 512)
      have h2 := mod_38.symm.of_dvd (by norm_num : (2 ^ 8 : ℤ) ∣ 512)
      have h3 : (256 : ℤ) ≡ 384 + 2 ^ 7 [ZMOD 2 ^ 8] := by decide
      exact h1.trans (h3.trans (h2.symm.add_right _))
  · refine ⟨5, by simp, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hv38, hv134]
      · simp [hv62, hv134]
      · simp [hv86, hv134]
      · simp [hv110, hv134]
      · simp [hv158, hv134]
      · simp [hv182, hv134]
    · have h1 := mod_326.symm
      have h2 := mod_134.symm
      have h3 : (0 : ℤ) ≡ 256 + 2 ^ 8 [ZMOD 2 ^ 9] := by decide
      exact h1.trans (h3.trans (h2.symm.add_right _))
