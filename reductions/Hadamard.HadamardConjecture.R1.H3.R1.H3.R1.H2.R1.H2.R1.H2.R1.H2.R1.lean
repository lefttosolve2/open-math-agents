import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Opposite autocorrelations at composite projective indices

Spence's cubic-field construction supplies a pair of sign rows with
off-zero autocorrelation sum +2. Szekeres's square subgroup construction
supplies the opposite value at odd lengths k for which 2k+1 is a prime
power. The Goethals–Seidel array combines the two pairs, yielding the
balanced blocks required by the parent. The specialization q=13, k=183
survives all previous exclusions.
-/

open scoped BigOperators Matrix

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Two pairs of sign rows with opposite autocorrelations give a Goethals–Seidel matrix. -/
theorem assemble : ∀ u : ℕ,
  (∃ a b : ZMod (u+1) → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) =
      if t = 0 then 2 * ((u+1 : ℕ) : ℝ) else 2) →
  (∃ a b : ZMod (u+1) → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) =
      if t = 0 then 2 * ((u+1 : ℕ) : ℝ) else -2) →
    ∃ M, Hadamard.IsHadamard' (n := 4*(u+1)) M := by
  rintro u ⟨a,b,ha,hb,hab⟩ ⟨c,d,hc,hd,hcd⟩
  let G := ZMod (u+1)

  let tag : ((G ⊕ G) ⊕ (G ⊕ G)) → Fin 4
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr (.inl _) => 2
    | .inr (.inr _) => 3

  let point : ((G ⊕ G) ⊕ (G ⊕ G)) → G
    | .inl (.inl x) | .inl (.inr x) | .inr (.inl x) | .inr (.inr x) => x

  let straight (a : G → ℝ) (x y : G) : ℝ := a (y - x)
  let plus (a : G → ℝ) (x y : G) : ℝ := a (x + y)
  let minus (a : G → ℝ) (x y : G) : ℝ := a (-x - y)

  let array (a b c d : G → ℝ) : Matrix ((G ⊕ G) ⊕ (G ⊕ G)) ((G ⊕ G) ⊕ (G ⊕ G)) ℝ
    | .inl (.inl x), .inl (.inl y) => straight a x y
    | .inl (.inl x), .inl (.inr y) => plus b x y
    | .inl (.inl x), .inr (.inl y) => plus c x y
    | .inl (.inl x), .inr (.inr y) => plus d x y
    | .inl (.inr x), .inl (.inl y) => -plus b x y
    | .inl (.inr x), .inl (.inr y) => straight a x y
    | .inl (.inr x), .inr (.inl y) => minus d x y
    | .inl (.inr x), .inr (.inr y) => -minus c x y
    | .inr (.inl x), .inl (.inl y) => -plus c x y
    | .inr (.inl x), .inl (.inr y) => -minus d x y
    | .inr (.inl x), .inr (.inl y) => straight a x y
    | .inr (.inl x), .inr (.inr y) => minus b x y
    | .inr (.inr x), .inl (.inl y) => -plus d x y
    | .inr (.inr x), .inl (.inr y) => minus c x y
    | .inr (.inr x), .inr (.inl y) => -minus b x y
    | .inr (.inr x), .inr (.inr y) => straight a x y

  have array_signs (a b c d : G → ℝ)
      (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
      (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
      (i j : ((G ⊕ G) ⊕ (G ⊕ G))) : array a b c d i j = 1 ∨ array a b c d i j = -1 := by
    have minus_sign (r : ℝ) (hr : r = 1 ∨ r = -1) : -r = 1 ∨ -r = -1 := by
      rcases hr with h | h <;> simp [h]
    rcases i with (x | x) | (x | x) <;> rcases j with (y | y) | (y | y) <;>
      simp only [array, straight, plus, minus] <;>
      first | exact ha _ | exact hb _ | exact hc _ | exact hd _
            | exact minus_sign _ (hb _) | exact minus_sign _ (hc _) | exact minus_sign _ (hd _)

  let pacf (a : G → ℝ) (t : G) : ℝ := ∑ z, a z * a (z + t)

  let jointPACF (a b c d : G → ℝ) (t : G) : ℝ := pacf a t + pacf b t + pacf c t + pacf d t

  have straight_dot (a : G → ℝ) (x y : G) :
      (∑ z, straight a x z * straight a y z) = pacf a (x - y) := by
    unfold pacf straight
    rw [← Equiv.sum_comp (Equiv.subRight x) (fun z => a z * a (z + (x - y)))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [Equiv.subRight_apply]
    rw [show z - x + (x - y) = z - y by abel]

  have plus_dot (a : G → ℝ) (x y : G) :
      (∑ z, plus a x z * plus a y z) = pacf a (x - y) := by
    unfold pacf plus
    rw [← Equiv.sum_comp (Equiv.addLeft y) (fun z => a z * a (z + (x - y)))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    change a (x + z) * a (y + z) = a (y + z) * a (y + z + (x - y))
    rw [show y + z + (x - y) = x + z by abel, mul_comm]

  have minus_dot (a : G → ℝ) (x y : G) :
      (∑ z, minus a x z * minus a y z) = pacf a (x - y) := by
    unfold pacf minus
    rw [← Equiv.sum_comp (Equiv.subLeft (-x)) (fun z => a z * a (z + (x - y)))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [Equiv.subLeft_apply]
    rw [show -x - z + (x - y) = -y - z by abel]

  have plus_straight (a b : G → ℝ) (x y : G) :
      (∑ z, plus b x z * straight a y z) = ∑ z, straight a x z * plus b y z := by
    unfold plus straight
    rw [← Equiv.sum_comp (Equiv.addRight (x - y)) (fun z => a (z - x) * b (y + z))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    change b (x + z) * a (z - y) = a (z + (x - y) - x) * b (y + (z + (x - y)))
    rw [show z + (x - y) - x = z - y by abel,
      show y + (z + (x - y)) = x + z by abel, mul_comm]

  have minus_straight (a b : G → ℝ) (x y : G) :
      (∑ z, minus b x z * straight a y z) = ∑ z, straight a x z * minus b y z := by
    unfold minus straight
    rw [← Equiv.sum_comp (Equiv.addRight (x - y)) (fun z => a (z - x) * b (-y - z))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    change b (-x - z) * a (z - y) = a (z + (x - y) - x) * b (-y - (z + (x - y)))
    rw [show z + (x - y) - x = z - y by abel,
      show -y - (z + (x - y)) = -x - z by abel, mul_comm]

  have plus_minus_swap (a b : G → ℝ) (x y : G) :
      (∑ z, plus a x z * minus b y z) = ∑ z, plus b x z * minus a y z := by
    unfold plus minus
    rw [← Equiv.sum_comp (Equiv.subLeft (-x - y)) (fun z => b (x + z) * a (-y - z))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [Equiv.subLeft_apply]
    rw [show x + (-x - y - z) = -y - z by abel,
      show -y - (-x - y - z) = x + z by abel, mul_comm]

  have minus_minus (a b : G → ℝ) (x y : G) :
      (∑ z, minus b x z * minus a y z) = ∑ z, plus a x z * plus b y z := by
    unfold plus minus
    rw [← Equiv.sum_comp (Equiv.subLeft (-x - y)) (fun z => a (x + z) * b (y + z))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [Equiv.subLeft_apply]
    rw [show x + (-x - y - z) = -y - z by abel,
      show y + (-x - y - z) = -x - z by abel, mul_comm]

  have row_dot_le (a b c d : G → ℝ) (i j : ((G ⊕ G) ⊕ (G ⊕ G))) (h : tag i ≤ tag j) :
      (∑ z, array a b c d i z * array a b c d j z) =
        if tag i = tag j then jointPACF a b c d (point i - point j) else 0 := by
    rcases i with (x | x) | (x | x) <;> rcases j with (y | y) | (y | y)
    all_goals simp [tag] at h
    all_goals simp only [Fintype.sum_sum_type, array, tag, point, jointPACF,
      mul_neg, neg_mul, Finset.sum_neg_distrib, straight_dot, plus_dot, minus_dot,
      plus_straight, minus_straight, minus_minus]
    all_goals simp [Fin.ext_iff]
    all_goals first
      | rw [plus_minus_swap c d x y]
      | rw [plus_minus_swap b d x y]
      | rw [plus_minus_swap b c x y]
      | skip
    all_goals ring

  have row_dot (a b c d : G → ℝ) (i j : ((G ⊕ G) ⊕ (G ⊕ G))) :
      (∑ z, array a b c d i z * array a b c d j z) =
        if tag i = tag j then jointPACF a b c d (point i - point j) else 0 := by
    by_cases h : tag i ≤ tag j
    · exact row_dot_le a b c d i j h
    · have hs := row_dot_le a b c d j i (le_of_not_ge h)
      have hn : tag i ≠ tag j := fun e => h e.le
      have hm : (∑ z, array a b c d i z * array a b c d j z) =
          ∑ z, array a b c d j z * array a b c d i z :=
        Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hm, hs, if_neg hn, if_neg (Ne.symm hn)]
  have h (t : G) : jointPACF a b c d t = if t = 0 then 4 * (Fintype.card G : ℝ) else 0 := by
    have hp := hab t
    have hn := hcd t
    change pacf a t + pacf b t = _ at hp
    change pacf c t + pacf d t = _ at hn
    unfold jointPACF
    change _ = if t = 0 then 4 * (Fintype.card (ZMod (u+1)) : ℝ) else 0
    rw [ZMod.card]
    by_cases ht : t = 0 <;> simp [ht] at hp hn ⊢ <;> linarith
  rw [← ZMod.card (u+1)]
  change ∃ M, Hadamard.IsHadamard' (n := 4*Fintype.card G) M
  have dot (i j : ((G ⊕ G) ⊕ (G ⊕ G))) : (∑ z, array a b c d i z * array a b c d j z) =
      if i = j then 4 * (Fintype.card G : ℝ) else 0 := by
    rw [row_dot, h]
    rcases i with (x | x) | (x | x) <;> rcases j with (y | y) | (y | y) <;>
      simp [tag, point, Fin.ext_iff, sub_eq_zero]
  let e : Fin (4 * Fintype.card G) ≃ ((G ⊕ G) ⊕ (G ⊕ G)) :=
    (Fintype.equivFinOfCardEq (by simp; omega)).symm
  refine ⟨Matrix.of fun i j => array a b c d (e j) (e i), ?_, ?_⟩
  · intro i j
    simpa using array_signs a b c d ha hb hc hd (e j) (e i)
  · ext i j
    rw [Matrix.mul_apply, Matrix.natCast_apply]
    change (∑ z, array a b c d (e i) (e z) * array a b c d (e j) (e z)) = _
    rw [e.sum_comp (fun z => array a b c d (e i) z * array a b c d (e j) z)]
    simpa [e.injective.eq_iff, Nat.cast_mul] using dot (e i) (e j)

def H1 : Prop := ∀ q : ℕ, IsPrimePow q → Odd q →
  (∃ a b : ZMod (q^2+q+1) → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) =
      if t = 0 then 2 * ((q^2+q+1 : ℕ) : ℝ) else 2)

def H2 : Prop := ∀ u : ℕ, Odd (u+1) → IsPrimePow (2*(u+1)+1) →
  (∃ a b : ZMod (u+1) → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) =
      if t = 0 then 2 * ((u+1 : ℕ) : ℝ) else -2)

def H3 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ Nat.Prime (q^2+q+1) ∧ k = q^2+q+1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ IsPrimePow (2*k+1) ∧ k = q^2+q+1) →
    ∃ B : Fin (4*k-5) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k)

/-- The order-732 case survives both Paley tests, the Spence tower and
the prime projective-index condition. -/
theorem witness_183 :
    Odd 183 ∧ 2 ≤ 183 ∧ 183 ≠ 23 ∧ 183 ≠ 29 ∧
    ¬ IsPrimePow (4*183-1) ∧ ¬ IsPrimePow (2*183-1) ∧
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*183 = q^t*(q+1)) ∧
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ Nat.Prime (q^2+q+1) ∧ 183 = q^2+q+1) ∧
    (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ IsPrimePow (2*183+1) ∧ 183 = q^2+q+1) := by
  have h4 : ¬ IsPrimePow (4*183-1) := by decide +kernel
  refine ⟨by decide, by decide, by decide, by decide, h4, by decide +kernel, ?_, ?_, ?_⟩
  · rintro ⟨q,t,hq,hm,ho⟩
    cases t with
    | zero =>
      simp only [pow_zero, one_mul] at ho
      exact h4 (by rwa [show 4*183-1 = q by omega])
    | succ t =>
      change 732 = q^(t+1)*(q+1) at ho
      have hqd : q ∣ 732 := by
        rw [ho]
        exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega : t+1 ≠ 0)) _
      have hs : q+1 ∣ 732 := by rw [ho]; exact dvd_mul_left ..
      have small := Nat.le_of_dvd (by decide : 0 < 732) hqd
      have enum : ∀ i : Fin 733, i.val % 4 = 3 → i.val ∣ 732 → i.val+1 ∣ 732 → i.val = 3 :=
        by decide +kernel
      have hq3 := enum ⟨q,by omega⟩ hm hqd hs
      change q = 3 at hq3
      subst q
      have h61 : 61 ∣ 3^(t+1)*(3+1) := ho ▸ (by decide : 61 ∣ 732)
      rcases (by norm_num : Nat.Prime 61).dvd_mul.mp h61 with h | h
      · exact (by decide : ¬ 61 ∣ 3) ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h)
      · exact (by decide : ¬ 61 ∣ 4) h
  · rintro ⟨q, _, _, prime, h⟩
    exact (by norm_num : ¬ Nat.Prime 183) (h.symm ▸ prime)
  · exact ⟨13, (by decide : Nat.Prime 13).isPrimePow, by decide,
      (by norm_num : Nat.Prime 367).isPrimePow, by decide⟩

theorem main : H1 → H2 → H3 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro positive negative rest k odd hk h23 h29 h4 h2 tower primeIndex
  by_cases fam : ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ IsPrimePow (2*k+1) ∧ k=q^2+q+1
  · obtain ⟨q, hp, ho, hh, rfl⟩ := fam
    obtain ⟨M,hM⟩ := assemble (q^2+q) (positive q hp ho) (negative (q^2+q) odd hh)
    exact OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.balanced_of_hadamard _ hk M hM
  · exact rest k odd hk h23 h29 h4 h2 tower primeIndex fam

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
