import OMAStatements.S_mo_314767

/-!
# Kraft's inequality controls the lower tail of prefix complexity

Source: https://mathoverflow.net/questions/314767
Credit: @pq321
-/

namespace PrefixMoments
open OMA.S_mo_314767 InformationTheory

private lemma weight_identity {p : ℝ} (hp : 0 < p) (k : ℕ) :
    p * Real.exp ((bits p - k) * Real.log 2) = (1 / 2 : ℝ)^k := by
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h : (bits p - k) * Real.log 2 = -Real.log p + (k : ℝ) * (-Real.log 2) := by
    unfold bits
    field_simp
    ring
  rw [h, Real.exp_add, Real.exp_neg, Real.exp_log hp, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  field_simp

private lemma sq_bound {z : ℝ} (hz : 0 ≤ z) :
    z^2 ≤ (2 / Real.log 2)^2 * Real.exp (z * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let y := z * Real.log 2 / 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have he : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hs := mul_self_le_mul_self hy he
  rw [← Real.exp_add] at hs
  have ha : y + y = z * Real.log 2 := by dsimp [y]; ring
  rw [ha] at hs
  calc
    z^2 = (2 / Real.log 2)^2 * (y*y) := by dsimp [y]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg _)

private lemma compare {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ i, 0 < p i)
    (f g : α → ℝ) {A : ℝ} (h : ∑ i, p i * (f i - g i)^2 ≤ A) :
    moment p f ≤ 2 * moment p g + 2 * A := by
  calc
    moment p f ≤ ∑ i, (2 * (p i * (g i - entropy p)^2) + 2 * (p i * (f i-g i)^2)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (f i - entropy p)^2 ≤ 2*(g i - entropy p)^2 + 2*(f i - g i)^2 := by
        nlinarith [sq_nonneg ((f i - g i) - (g i - entropy p))]
      linarith only [mul_le_mul_of_nonneg_left hi (hp i).le]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold moment
      linarith

theorem result : type_of% @OMA.S_mo_314767.main := by
  classical
  intro n U hU reach p hp hsum B hB hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have shortest (x : Fin n) : ∃ w, U w = some x ∧ w.length = complexity U x := by
    obtain ⟨w, hw⟩ := reach x
    exact Nat.sInf_mem (s := {k : ℕ | ∃ v, U v = some x ∧ v.length = k})
      ⟨w.length, w, hw, rfl⟩
  choose w decode len using shortest
  have inj : Function.Injective w := by
    intro x y e
    exact Option.some.inj ((decode x).symm.trans ((congrArg U e).trans (decode y)))
  let S := Finset.univ.image w
  have sub : (S : Set (List Bool)) ⊆ {v | ∃ x, U v = some x} := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, decode x⟩
  have hS : UniquelyDecodable (S : Set (List Bool)) :=
    fun a b ha hb => hU a b (fun v hv => sub (ha v hv)) (fun v hv => sub (hb v hv))
  have hk : ∑ x : Fin n, (1/2 : ℝ)^(complexity U x) ≤ 1 := by
    have h := kraft_mcmillan_inequality hS
    unfold S at h
    rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)] at h
    simpa [len] using h
  let k : Fin n → ℝ := fun x => complexity U x
  let I : Fin n → ℝ := fun x => bits (p x)
  let D := (2 / Real.log 2)^2
  have hw (i : Fin n) : p i * Real.exp ((I i - k i) * Real.log 2) = (1/2 : ℝ)^(complexity U i) :=
    weight_identity (hp i) _
  have hsq : ∑ i, p i * (k i - I i)^2 ≤ B^2 + D := by
    calc
      _ ≤ ∑ i : Fin n, (B^2 * p i + D * (1/2 : ℝ)^(complexity U i)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : I i ≤ k i
        · have hi : k i - I i ≤ B := by linarith [show k i ≤ I i + B from hc i]
          have hh := mul_self_le_mul_self (sub_nonneg.mpr h) hi
          have hpow : 0 ≤ D * (1/2 : ℝ)^(complexity U i) := by dsimp [D]; positivity
          nlinarith [mul_le_mul_of_nonneg_left hh (hp i).le]
        · have hh := mul_le_mul_of_nonneg_left (sq_bound (sub_nonneg.mpr (le_of_not_ge h))) (hp i).le
          rw [← hw i]
          dsimp only [D]
          nlinarith [mul_nonneg (sq_nonneg B) (hp i).le]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
        linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ D from sq_nonneg _)]
  refine ⟨?_, compare hp k I hsq, compare hp I k ?_⟩
  · intro t
    calc
      _ ≤ ∑ i : Fin n, Real.exp (-t * Real.log 2) * (1/2 : ℝ)^(complexity U i) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · change t ≤ I i - k i at h
          rw [← hw i]
          have he : 1 ≤ Real.exp (-t * Real.log 2 + (I i - k i)*Real.log 2) := by
            apply Real.one_le_exp_iff.mpr
            nlinarith [mul_nonneg (sub_nonneg.mpr h) hl.le]
          rw [Real.exp_add] at he
          linarith only [mul_le_mul_of_nonneg_left he (hp i).le]
        · positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left hk (Real.exp_pos (-t * Real.log 2)).le
  · simpa only [sub_sq_comm (I _) (k _)] using hsq

end PrefixMoments

theorem OMA.solution : type_of% @OMA.S_mo_314767.main := PrefixMoments.result
