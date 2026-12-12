import OMAStatements.S_mo_432381
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_432381

namespace OMA.X432381

variable {R : Type} [CommRing R]
variable {m : ℕ}

def cr (j l : Fin m) : ℕ := (j.val + l.val) / m

theorem val_add_eq (j l : Fin m) : j.val + l.val = (j + l).val + m * cr j l := by
  rw [Fin.val_add, cr]; exact (Nat.mod_add_div _ _).symm

theorem cr_comm (j l : Fin m) : cr j l = cr l j := by unfold cr; rw [Nat.add_comm]

variable [NeZero m]

theorem cr_zero_left (l : Fin m) : cr 0 l = 0 := by
  unfold cr; simp [Nat.div_eq_of_lt l.isLt]

theorem cr_zero_right (l : Fin m) : cr l 0 = 0 := by rw [cr_comm, cr_zero_left]

theorem cocycle (j t z : Fin m) : cr j t + cr (j + t) z = cr j (t + z) + cr t z := by
  have h1 : cr j t + cr (j + t) z = (j.val + t.val + z.val) / m := by
    rw [val_add_eq j t, add_right_comm, Nat.add_mul_div_left _ _ (NeZero.pos m)]
    unfold cr; ring
  have h2 : cr j (t + z) + cr t z = (j.val + t.val + z.val) / m := by
    rw [add_assoc, val_add_eq t z, ← add_assoc, Nat.add_mul_div_left _ _ (NeZero.pos m)]
    unfold cr; ring
  rw [h1, h2]

theorem mod_iff (j l r : Fin m) : (j.val + l.val) % m = r.val ↔ l = r - j := by
  rw [← Fin.val_add, ← Fin.ext_iff]
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem conv_sum (F : Fin m → Fin m → R) (r : Fin m) :
    (∑ j : Fin m, ∑ l : Fin m, if (j.val + l.val) % m = r.val then F j l else 0) =
      ∑ j, F j (r - j) := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [mod_iff]
  simp

theorem mul_spec (ε : Rˣ) (a b : SchoofAlg R m) (i r : Fin m) :
    schoofMul ε a b i r = ∑ j, (ε : R) ^ (i.val * cr j (r - j)) * (a i j * b i (r - j)) := by
  unfold schoofMul
  exact conv_sum (fun j l => (ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l)) r

theorem mul_assoc' (ε : Rˣ) (a b c : SchoofAlg R m) :
    schoofMul ε (schoofMul ε a b) c = schoofMul ε a (schoofMul ε b c) := by
  funext i r
  simp only [mul_spec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Equiv.sum_comp (Equiv.addLeft j)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, sub_add_eq_sub_sub]
  have hc := cocycle j t (r - j - t)
  rw [show t + (r - j - t) = r - j by abel] at hc
  have : (ε : R) ^ (i.val * cr (j + t) (r - j - t)) * (ε : R) ^ (i.val * cr j t) =
      (ε : R) ^ (i.val * cr j (r - j)) * (ε : R) ^ (i.val * cr t (r - j - t)) := by
    rw [← pow_add, ← pow_add, ← mul_add, ← mul_add, add_comm, hc]
  linear_combination (a i j * b i t * c i (r - j - t)) * this

theorem mul_comm' (ε : Rˣ) (a b : SchoofAlg R m) : schoofMul ε a b = schoofMul ε b a := by
  funext i r
  simp only [mul_spec]
  rw [← Equiv.sum_comp (Equiv.subLeft r)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [cr_comm]; ring

theorem one_mul' (ε : Rˣ) (a : SchoofAlg R m) : schoofMul ε schoofOne a = a := by
  funext i r
  simp only [mul_spec]
  rw [Finset.sum_eq_single 0]
  · simp [schoofOne, cr_zero_left]
  · intro j _ hj
    have : ¬ (j.val = 0) := fun h => hj (Fin.ext h)
    simp [schoofOne, this]
  · simp

theorem counit_spec (a : SchoofAlg R m) : schoofCounit a = ∑ j, a 0 j := by
  unfold schoofCounit
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : ¬ (i.val = 0) := fun h => hi (Fin.ext h)
    simp [this]
  · simp

theorem counit_mul (ε : Rˣ) (a b : SchoofAlg R m) :
    schoofCounit (schoofMul ε a b) = schoofCounit a * schoofCounit b := by
  simp only [counit_spec, mul_spec, Fin.val_zero, zero_mul, pow_zero, one_mul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact (Equiv.sum_comp (Equiv.subRight j) (fun r => a 0 j * b 0 r))

theorem counit_one : schoofCounit (schoofOne (R := R) (m := m)) = 1 := by
  rw [counit_spec, Finset.sum_eq_single 0]
  · simp [schoofOne]
  · intro j _ hj
    have : ¬ (j.val = 0) := fun h => hj (Fin.ext h)
    simp [schoofOne, this]
  · simp


theorem key_exp (ε : Rˣ) (a b : ℕ) :
    (ε : R) ^ a * (↑ε⁻¹ : R) ^ b = ((ε ^ ((a : ℤ) - b) : Rˣ) : R) := by
  rw [zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    ← inv_pow, Units.val_pow_eq_pow_val]

theorem exp_eq (ε : Rˣ) (a b c d : ℕ) (h : (a : ℤ) - b = c - d) :
    (ε : R) ^ a * (↑ε⁻¹ : R) ^ b = (ε : R) ^ c * (↑ε⁻¹ : R) ^ d := by
  rw [key_exp, key_exp, h]

theorem comul_spec (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) (i j k l : Fin m) :
    schoofComul hm ε a i j k l =
      if j = l then (↑ε⁻¹ : R) ^ (j.val * cr i k) * a (i + k) j else 0 := by
  unfold schoofComul
  rw [show (⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i + k from
    Fin.ext (Fin.val_add i k).symm]
  rfl

theorem comulLeft_spec (hm : 0 < m) (ε : Rˣ) (t : SchoofTensor R m) (i₁ j₁ i₂ j₂ i₃ j₃ : Fin m) :
    comulLeft hm ε t i₁ j₁ i₂ j₂ i₃ j₃ =
      if j₁ = j₂ then (↑ε⁻¹ : R) ^ (j₁.val * cr i₁ i₂) * t (i₁ + i₂) j₁ i₃ j₃ else 0 := by
  unfold comulLeft
  rw [show (⟨(i₁.val + i₂.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i₁ + i₂ from
    Fin.ext (Fin.val_add _ _).symm]
  rfl

theorem comulRight_spec (hm : 0 < m) (ε : Rˣ) (t : SchoofTensor R m) (i₁ j₁ i₂ j₂ i₃ j₃ : Fin m) :
    comulRight hm ε t i₁ j₁ i₂ j₂ i₃ j₃ =
      if j₂ = j₃ then (↑ε⁻¹ : R) ^ (j₂.val * cr i₂ i₃) * t i₁ j₁ (i₂ + i₃) j₂ else 0 := by
  unfold comulRight
  rw [show (⟨(i₂.val + i₃.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i₂ + i₃ from
    Fin.ext (Fin.val_add _ _).symm]
  rfl

theorem coassoc (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) :
    comulLeft hm ε (schoofComul hm ε a) = comulRight hm ε (schoofComul hm ε a) := by
  funext i₁ j₁ i₂ j₂ i₃ j₃
  simp only [comulLeft_spec, comulRight_spec, comul_spec]
  by_cases h12 : j₁ = j₂ <;> by_cases h23 : j₂ = j₃
  · subst h12; subst h23
    simp only [if_true]
    have hc := cocycle i₁ i₂ i₃
    rw [add_assoc]
    have : (↑ε⁻¹ : R) ^ (j₁.val * cr i₁ i₂) * (↑ε⁻¹ : R) ^ (j₁.val * cr (i₁ + i₂) i₃) =
        (↑ε⁻¹ : R) ^ (j₁.val * cr i₂ i₃) * (↑ε⁻¹ : R) ^ (j₁.val * cr i₁ (i₂ + i₃)) := by
      rw [← pow_add, ← pow_add, ← mul_add, ← mul_add, hc, add_comm]
    linear_combination (a (i₁ + (i₂ + i₃)) j₁) * this
  all_goals (split_ifs <;> simp_all)

theorem counitLeft_spec (t : SchoofTensor R m) (k l : Fin m) :
    counitLeft t k l = ∑ j, t 0 j k l := by
  unfold counitLeft
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : ¬ (i.val = 0) := fun h => hi (Fin.ext h)
    simp [this]
  · simp

theorem counitRight_spec (t : SchoofTensor R m) (i j : Fin m) :
    counitRight t i j = ∑ l, t i j 0 l := by
  unfold counitRight
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : ¬ (i.val = 0) := fun h => hi (Fin.ext h)
    simp [this]
  · simp

theorem counitLeft_comul (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) :
    counitLeft (schoofComul hm ε a) = a := by
  funext k l
  simp [counitLeft_spec, comul_spec, cr_zero_left]

theorem counitRight_comul (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) :
    counitRight (schoofComul hm ε a) = a := by
  funext i j
  simp [counitRight_spec, comul_spec, cr_zero_right]

theorem comul_one (hm : 0 < m) (ε : Rˣ) :
    schoofComul hm ε (schoofOne (R := R)) =
      fun _ j _ l => if j.val = 0 ∧ l.val = 0 then 1 else 0 := by
  funext i j k l
  simp only [comul_spec, schoofOne]
  by_cases hjl : j = l
  · subst hjl
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj]
  · simp only [hjl, if_false]
    rw [if_neg]
    exact fun h => hjl (Fin.ext (h.1.trans h.2.symm))

theorem comul_mul (hm : 0 < m) (ε : Rˣ) (a b : SchoofAlg R m) :
    schoofComul hm ε (schoofMul ε a b) =
      schoofTensorMul ε (schoofComul hm ε a) (schoofComul hm ε b) := by
  funext i j k l
  unfold schoofTensorMul
  have inner : ∀ j₁ j₂ : Fin m, (∑ l₁ : Fin m, ∑ l₂ : Fin m,
      if (j₁.val + j₂.val) % m = j.val ∧ (l₁.val + l₂.val) % m = l.val then
        (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) + k.val * ((l₁.val + l₂.val) / m)) *
          (schoofComul hm ε a i j₁ k l₁ * schoofComul hm ε b i j₂ k l₂) else 0) =
      if (j₁.val + j₂.val) % m = j.val ∧ (j₁.val + j₂.val) % m = l.val then
        (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) + k.val * ((j₁.val + j₂.val) / m)) *
          (schoofComul hm ε a i j₁ k j₁ * schoofComul hm ε b i j₂ k j₂) else 0 := by
    intro j₁ j₂
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single j₂]
      · intro l₂ _ hl
        simp [comul_spec, Ne.symm hl]
      · simp
    · intro l₁ _ hl
      refine Finset.sum_eq_zero (fun l₂ _ => ?_)
      simp [comul_spec, Ne.symm hl]
    · simp
  simp only [inner]
  by_cases hjl : j = l
  · subst hjl
    simp only [and_self, comul_spec, if_true, mul_spec, Finset.mul_sum]
    rw [conv_sum (fun j₁ j₂ => (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) +
      k.val * ((j₁.val + j₂.val) / m)) * ((↑ε⁻¹ : R) ^ (j₁.val * cr i k) * a (i + k) j₁ *
        ((↑ε⁻¹ : R) ^ (j₂.val * cr i k) * b (i + k) j₂)))]
    refine Finset.sum_congr rfl (fun j₁ _ => ?_)
    have h1 := val_add_eq i k
    have h2 := val_add_eq j₁ (j - j₁)
    rw [add_sub_cancel] at h2
    have : (↑ε⁻¹ : R) ^ (j.val * cr i k) * (ε : R) ^ ((i + k).val * cr j₁ (j - j₁)) =
        (ε : R) ^ (i.val * ((j₁.val + (j - j₁).val) / m) + k.val * ((j₁.val + (j - j₁).val) / m)) *
        ((↑ε⁻¹ : R) ^ (j₁.val * cr i k) * (↑ε⁻¹ : R) ^ ((j - j₁).val * cr i k)) := by
      rw [← pow_add, mul_comm, exp_eq]
      change ((i + k).val * cr j₁ (j - j₁) : ℕ) - ((j.val * cr i k : ℕ) : ℤ) =
        ((i.val * cr j₁ (j - j₁) + k.val * cr j₁ (j - j₁) : ℕ) : ℤ) -
          ((j₁.val * cr i k + (j - j₁).val * cr i k : ℕ) : ℤ)
      push_cast
      have h1' : ((i.val : ℤ) + k.val) = (i + k).val + m * cr i k := by exact_mod_cast h1
      have h2' : ((j₁.val : ℤ) + (j - j₁).val) = j.val + m * cr j₁ (j - j₁) := by exact_mod_cast h2
      linear_combination (↑(cr i k) : ℤ) * h2' - (↑(cr j₁ (j - j₁)) : ℤ) * h1'
    linear_combination (a (i + k) j₁ * b (i + k) (j - j₁)) * this
  · rw [comul_spec, if_neg hjl]
    refine (Finset.sum_eq_zero (fun j₁ _ => Finset.sum_eq_zero (fun j₂ _ => ?_))).symm
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hjl (Fin.ext (h1.symm.trans h2))


def fac (ε : Rˣ) (i r : Fin m) : R :=
  if r.val = 0 then 1 else (ε : R) ^ ((-r).val * cr i (-i)) * (↑ε⁻¹ : R) ^ i.val

theorem antipode_spec (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) (i j : Fin m) :
    schoofAntipode hm ε a i j = fac ε i j * a (-i) (-j) := by
  unfold schoofAntipode fac
  rw [show (⟨(m - i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = -i from Fin.ext (Fin.val_neg' i).symm,
    show (⟨(m - j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = -j from Fin.ext (Fin.val_neg' j).symm]
  split_ifs <;> simp [cr]

theorem cr_neg {j : Fin m} (hj : j ≠ 0) : cr j (-j) = 1 := by
  have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
  have : (-j).val = m - j.val := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt]; have := j.isLt; omega
  unfold cr; rw [this, Nat.add_sub_cancel' j.isLt.le, Nat.div_self (NeZero.pos m)]

theorem tm_left (f : SchoofAlg R m → SchoofAlg R m) (t : SchoofTensor R m) (i r k s : Fin m) :
    tensorMap f id t i r k s = ∑ i', ∑ j', t i' j' k s * f (schoofBasis i' j') i r := by
  unfold tensorMap
  refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ => ?_))
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single s]
    · simp [schoofBasis]
    · intro l _ hl; simp [schoofBasis, Ne.symm hl]
    · simp
  · intro k' _ hk
    refine Finset.sum_eq_zero (fun l _ => ?_)
    simp [schoofBasis, Ne.symm hk]
  · simp

theorem tm_right (g : SchoofAlg R m → SchoofAlg R m) (t : SchoofTensor R m) (i r k s : Fin m) :
    tensorMap id g t i r k s = ∑ k', ∑ l', t i r k' l' * g (schoofBasis k' l') k s := by
  unfold tensorMap
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun l' _ => ?_))
      simp [schoofBasis]
    · intro j _ hj
      refine Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l' _ => ?_))
      simp [schoofBasis, Ne.symm hj]
    · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero (fun j' _ => Finset.sum_eq_zero (fun k' _ =>
      Finset.sum_eq_zero (fun l' _ => ?_)))
    simp [schoofBasis, Ne.symm hi]
  · simp

theorem sum_basis_S (hm : 0 < m) (ε : Rˣ) (X : Fin m → Fin m → R) (i r : Fin m) :
    (∑ i', ∑ j', X i' j' * schoofAntipode hm ε (schoofBasis i' j') i r) =
      X (-i) (-r) * fac ε i r := by
  simp only [antipode_spec]
  rw [Finset.sum_eq_single (-i)]
  · rw [Finset.sum_eq_single (-r)]
    · simp [schoofBasis]
    · intro j _ hj; simp [schoofBasis, Ne.symm hj]
    · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero (fun j' _ => ?_)
    simp [schoofBasis, Ne.symm hi]
  · simp

theorem conv_spec (hm : 0 < m) (ε : Rˣ) (f g : SchoofAlg R m → SchoofAlg R m)
    (a : SchoofAlg R m) (i r : Fin m) :
    schoofConv hm ε f g a i r = ∑ j, (ε : R) ^ (i.val * cr j (r - j)) *
      tensorMap f g (schoofComul hm ε a) i j i (r - j) := by
  unfold schoofConv
  exact conv_sum (fun j l => (ε : R) ^ (i.val * ((j.val + l.val) / m)) *
    tensorMap f g (schoofComul hm ε a) i j i l) r

theorem one_apply (i r : Fin m) : (schoofOne : SchoofAlg R m) i r = if r = 0 then 1 else 0 := by
  unfold schoofOne
  by_cases h : r = 0
  · simp [h]
  · have : ¬ r.val = 0 := fun h' => h (Fin.ext h')
    simp [h, this]

theorem fac_cancel (ε : Rˣ) (i j : Fin m) (hj : j ≠ 0) :
    (ε : R) ^ (i.val * cr j (-j)) * fac ε i j * (↑ε⁻¹ : R) ^ ((-j).val * cr i (-i)) = 1 := by
  have hv : ¬ j.val = 0 := fun h => hj (Fin.ext h)
  unfold fac
  rw [if_neg hv, cr_neg hj, mul_one]
  have := exp_eq ε (i.val + (-j).val * cr i (-i)) (i.val + (-j).val * cr i (-i)) 0 0 (by simp)
  simp only [pow_zero, mul_one, pow_add] at this
  linear_combination this

theorem antipode_left (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) :
    schoofConv hm ε (schoofAntipode hm ε) id a = schoofSmul (schoofCounit a) schoofOne := by
  funext i r
  rw [conv_spec]
  simp only [tm_left, sum_basis_S, comul_spec, schoofSmul, one_apply, counit_spec]
  by_cases hr : r = 0
  · subst hr
    simp only [zero_sub, if_true, neg_add_cancel, mul_one]
    rw [← Equiv.sum_comp (Equiv.neg (Fin m)) (fun j => a 0 j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Equiv.neg_apply]
    by_cases hj : j = 0
    · subst hj; simp [fac, cr_zero_left]
    · have := fac_cancel ε i j hj
      rw [cr_comm (-i) i]
      linear_combination (a 0 (-j)) * this
  · rw [if_neg hr, mul_zero]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg, zero_mul, mul_zero]
    intro h
    apply hr
    have h2 : r - j + j = -j + j := by rw [h]
    simpa using h2

theorem antipode_right (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) :
    schoofConv hm ε id (schoofAntipode hm ε) a = schoofSmul (schoofCounit a) schoofOne := by
  funext i r
  rw [conv_spec]
  simp only [tm_right, sum_basis_S, comul_spec, schoofSmul, one_apply, counit_spec]
  by_cases hr : r = 0
  · subst hr
    simp only [zero_sub, neg_neg, if_true, add_neg_cancel, mul_one]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j = 0
    · subst hj; simp [fac, cr_zero_left]
    · have := fac_cancel ε i (-j) (neg_ne_zero.2 hj)
      rw [neg_neg, cr_comm (-j) j] at this
      linear_combination (a 0 j) * this
  · rw [if_neg hr, mul_zero]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg, zero_mul, mul_zero]
    intro h
    apply hr
    have h2 : -(r - j) + r = j + r := by rw [← h]
    simpa using h2

theorem part1 (m : ℕ) (hm : 0 < m) (ε : Rˣ) : IsCommHopfAlg (R := R) hm ε := by
  have : NeZero m := ⟨hm.ne'⟩
  exact ⟨mul_assoc' ε, mul_comm' ε, one_mul' ε, coassoc hm ε, counitLeft_comul hm ε,
    counitRight_comul hm ε, comul_mul hm ε, comul_one hm ε, counit_mul ε, counit_one,
    antipode_left hm ε, antipode_right hm ε⟩


def scale (w : Rˣ) (a : SchoofAlg R m) : SchoofAlg R m := fun i j => (w : R) ^ (i.val * j.val) * a i j

theorem tm_scale (w : Rˣ) (t : SchoofTensor R m) (i r k s : Fin m) :
    tensorMap (scale w) (scale w) t i r k s =
      t i r k s * ((w : R) ^ (i.val * r.val) * (w : R) ^ (k.val * s.val)) := by
  unfold tensorMap
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single s]
        · simp [scale, schoofBasis]
        · intro l _ hl; simp [scale, schoofBasis, Ne.symm hl]
        · simp
      · intro k' _ hk
        refine Finset.sum_eq_zero (fun l' _ => ?_)
        simp [scale, schoofBasis, Ne.symm hk]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l' _ => ?_))
      simp [scale, schoofBasis, Ne.symm hj]
    · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero (fun j' _ => Finset.sum_eq_zero (fun k' _ =>
      Finset.sum_eq_zero (fun l' _ => ?_)))
    simp [scale, schoofBasis, Ne.symm hi]
  · simp

theorem hom_of (hm : 0 < m) (ε ε' w : Rˣ) (h : ε = ε' * w ^ m) :
    IsExtHopfHom hm ε ε' (scale w) := by
  have h0 : (⟨0, hm⟩ : Fin m) = 0 := Fin.ext (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; funext i j; simp only [scale, schoofAdd]; ring
  · intro r a; funext i j; simp only [scale, schoofSmul]; ring
  · funext i j
    simp only [scale, schoofOne]
    split_ifs with hj
    · simp [hj]
    · simp
  · intro a b; funext i r
    simp only [scale, mul_spec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : (ε : R) = (ε' : R) * (w : R) ^ m := by rw [h]; push_cast; rfl
    have hv := val_add_eq j (r - j)
    rw [add_sub_cancel] at hv
    have : (w : R) ^ (i.val * r.val) * (w : R) ^ (m * (i.val * cr j (r - j))) =
        (w : R) ^ (i.val * j.val) * (w : R) ^ (i.val * (r - j).val) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : i.val * (j.val + (r - j).val) = i.val * (r.val + m * cr j (r - j)) := by rw [hv]
      linarith [this]
    rw [e1, mul_pow, ← pow_mul]
    linear_combination ((ε' : R) ^ (i.val * cr j (r - j)) * a i j * b i (r - j)) * this
  · intro a
    simp only [counit_spec, scale, Fin.val_zero, zero_mul, pow_zero, one_mul]
  · intro a; funext i j k l
    rw [tm_scale]
    simp only [comul_spec, scale]
    split_ifs with hjl
    · subst hjl
      have e1 : (↑ε⁻¹ : R) = (↑ε'⁻¹ : R) * (↑w⁻¹ : R) ^ m := by
        rw [h]; simp only [mul_inv, inv_pow]; push_cast; ring
      have hv := val_add_eq i k
      have := exp_eq w (i.val * j.val + k.val * j.val) (m * (j.val * cr i k))
        ((i + k).val * j.val) 0 (by push_cast; rw [← sub_eq_zero]
                                    have : ((i.val : ℤ) + k.val) = (i + k).val + m * cr i k := by
                                      exact_mod_cast hv
                                    linear_combination (j.val : ℤ) * this)
      rw [pow_zero, mul_one] at this
      rw [e1, mul_pow, ← pow_mul]
      linear_combination (-((↑ε'⁻¹ : R) ^ (j.val * cr i k) * a (i + k) j)) * this
    · simp
  · intro i; funext i' j'
    simp only [scale, schoofBasis, h0]
    split_ifs with hh
    · rw [hh.2]; simp
    · simp
  · intro a j; simp only [scale, h0, Fin.val_zero, zero_mul, pow_zero, one_mul]

theorem scale_scale (w : Rˣ) (a : SchoofAlg R m) : scale w⁻¹ (scale w a) = a := by
  funext i j
  simp only [scale]
  rw [← mul_assoc, ← mul_pow]
  simp

theorem part2_back (hm : 0 < m) (ε ε' u : Rˣ) (h : ε' = ε * u ^ m) :
    ∃ f, IsExtHopfIso hm ε ε' f := by
  refine ⟨scale u⁻¹, hom_of hm ε ε' u⁻¹ (by rw [h, mul_assoc, ← mul_pow]; simp), scale u,
    hom_of hm ε' ε u h, fun a => ?_, fun b => ?_⟩
  · simpa using scale_scale u⁻¹ a
  · exact scale_scale u b


theorem mul_e0 (ε : Rˣ) (b : SchoofAlg R m) (i i' r : Fin m) :
    schoofMul ε (schoofBasis i 0) b i' r = if i' = i then b i' r else 0 := by
  rw [mul_spec]
  by_cases h : i' = i
  · rw [if_pos h, Finset.sum_eq_single 0]
    · simp [schoofBasis, h, cr_zero_left]
    · intro j _ hj; simp [schoofBasis, hj]
    · simp
  · rw [if_neg h]; refine Finset.sum_eq_zero (fun j _ => ?_); simp [schoofBasis, h]

theorem supp (hm : 0 < m) (ε ε' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m)
    (hf : IsExtHopfHom hm ε ε' f) (i i' j l : Fin m) (h : i' ≠ i) :
    f (schoofBasis i j) i' l = 0 := by
  obtain ⟨-, -, -, hmul, -, -, hfix, -⟩ := hf
  have h0 : (⟨0, hm⟩ : Fin m) = 0 := Fin.ext (by simp)
  have hfix0 : f (schoofBasis i 0) = schoofBasis i 0 := by rw [← h0]; exact hfix i
  have e1 : schoofMul ε (schoofBasis i 0) (schoofBasis i j) = schoofBasis i j := by
    funext i'' r
    rw [mul_e0]
    split_ifs with hh
    · rfl
    · simp [schoofBasis, hh]
  have := congrFun (congrFun (hmul (schoofBasis i 0) (schoofBasis i j)) i') l
  rw [e1, hfix0, mul_e0, if_neg h] at this
  exact this

theorem ceq (hm : 0 < m) (ε ε' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m)
    (hf : IsExtHopfHom hm ε ε' f) (o i k : Fin m) :
    (↑ε'⁻¹ : R) ^ (o.val * cr i k) * f (schoofBasis (i + k) o) (i + k) o =
      (↑ε⁻¹ : R) ^ (o.val * cr i k) * (f (schoofBasis i o) i o * f (schoofBasis k o) k o) := by
  have hc := congrFun (congrFun (congrFun (congrFun
    (hf.2.2.2.2.2.1 (schoofBasis (i + k) o)) i) o) k) o
  rw [comul_spec, if_pos rfl] at hc
  rw [hc]
  unfold tensorMap
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single o]
        · rw [comul_spec, if_pos rfl]; simp [schoofBasis]
        · intro l' _ hl; rw [comul_spec, if_neg (Ne.symm hl)]; simp
        · simp
      · intro k' _ hk
        refine Finset.sum_eq_zero (fun l' _ => ?_)
        rw [supp hm ε ε' f hf k' k l' o (Ne.symm hk)]; simp
      · simp
    · intro j' _ hj
      refine Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l' _ => ?_))
      simp [comul_spec, schoofBasis, hj]
    · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero (fun j' _ => Finset.sum_eq_zero (fun k' _ =>
      Finset.sum_eq_zero (fun l' _ => ?_)))
    rw [supp hm ε ε' f hf i' i j' o (Ne.symm hi)]; simp
  · simp

theorem part2_fwd (hm2 : 2 ≤ m) (hm : 0 < m) (ε ε' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m)
    (hf : IsExtHopfHom hm ε ε' f) : ∃ u : Rˣ, ε' = ε * u ^ m := by
  let o : Fin m := ⟨1, by omega⟩
  have hov : o.val = 1 := rfl
  have h0 : (⟨0, hm⟩ : Fin m) = 0 := Fin.ext (by simp)
  let c : Fin m → R := fun i => f (schoofBasis i o) i o
  have hc0 : c 0 = 1 := by
    have := hf.2.2.2.2.2.2.2 (schoofBasis 0 o) o
    rw [h0] at this
    simp only [c, this, schoofBasis]; simp
  have hceq : ∀ i k, (↑ε'⁻¹ : R) ^ (cr i k) * c (i + k) = (↑ε⁻¹ : R) ^ (cr i k) * (c i * c k) := by
    intro i k
    have := ceq hm ε ε' f hf o i k
    rw [hov, one_mul] at this
    exact this
  have hpow : ∀ n : ℕ, ∀ hn : n < m, c ⟨n, hn⟩ = c o ^ n := by
    intro n
    induction n with
    | zero =>
      intro hn
      have : (⟨0, hn⟩ : Fin m) = 0 := Fin.ext (by simp)
      rw [this, hc0, pow_zero]
    | succ n ih =>
      intro hn
      have e1 : (⟨n + 1, hn⟩ : Fin m) = ⟨n, by omega⟩ + o := by
        apply Fin.ext
        rw [Fin.val_add, hov]
        exact (Nat.mod_eq_of_lt hn).symm
      have e2 : cr (⟨n, by omega⟩ : Fin m) o = 0 := by
        unfold cr; rw [hov]
        exact Nat.div_eq_of_lt hn
      have := hceq ⟨n, by omega⟩ o
      rw [e2, pow_zero, pow_zero, one_mul, one_mul] at this
      rw [e1, this, ih (by omega), pow_succ]
  have e3 : o + (⟨m - 1, by omega⟩ : Fin m) = 0 := by
    apply Fin.ext
    rw [Fin.val_add, hov]
    simp [show 1 + (m - 1) = m by omega]
  have e4 : cr o (⟨m - 1, by omega⟩ : Fin m) = 1 := by
    unfold cr; rw [hov]
    simp only
    rw [show 1 + (m - 1) = m by omega, Nat.div_self hm]
  have key := hceq o ⟨m - 1, by omega⟩
  rw [e3, e4, hc0, hpow (m - 1) (by omega), pow_one, pow_one, mul_one, ← pow_succ',
    show m - 1 + 1 = m by omega] at key
  have hU : IsUnit (c o ^ m) := by
    have : c o ^ m = (ε : R) * (↑ε'⁻¹ : R) := by
      rw [key, ← mul_assoc]; simp
    rw [this]; exact (Units.isUnit _).mul (Units.isUnit _)
  have hU' : IsUnit (c o) := (isUnit_pow_iff (by omega)).1 hU
  refine ⟨hU'.unit⁻¹, ?_⟩
  have : ε'⁻¹ = ε⁻¹ * hU'.unit ^ m := by
    apply Units.ext; push_cast; rw [key]; simp
  rw [← inv_inv ε', this]
  simp [mul_inv, inv_pow, mul_comm]


theorem part2 (m : ℕ) (hm2 : 2 ≤ m) (hm : 0 < m) (ε ε' : Rˣ) :
    (∃ f, IsExtHopfIso (R := R) hm ε ε' f) ↔ ∃ u : Rˣ, ε' = ε * u ^ m := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨f, hf, -⟩
    exact part2_fwd hm2 hm ε ε' f hf
  · rintro ⟨u, hu⟩
    exact part2_back hm ε ε' u hu

theorem part3 (m : ℕ) (hm2 : 2 ≤ m) (hm : 0 < m) (ε : Rˣ) :
    (∃ f, IsExtHopfIso (R := R) hm ε 1 f) ↔ ∃ u : Rˣ, ε = u ^ m := by
  rw [part2 m hm2 hm]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u⁻¹, by rw [inv_pow, eq_inv_iff_mul_eq_one, ← hu]⟩
  · rintro ⟨u, hu⟩
    exact ⟨u⁻¹, by rw [hu, inv_pow, mul_inv_cancel]⟩

theorem part4 (k : Type) [Field k] (p : ℕ) (hp : Nat.Prime p)
    (hs : ∀ y : k, ∃ x : k, x ^ p = y) (ε : kˣ) : ∃ f, IsExtHopfIso (R := k) hp.pos ε 1 f := by
  obtain ⟨x, hx⟩ := hs ε
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hx
    exact ε.ne_zero hx.symm
  refine (part3 p hp.two_le hp.pos ε).2 ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  simp [hx]

theorem part5a (p : ℕ) (hp : Nat.Prime p) (hnzd : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hred : ∀ x : R, (p : R) ∣ x ^ p → (p : R) ∣ x) (a : R) (q : Rˣ)
    (hq : (q : R) = 1 + (p : R) * a) (hex : ∃ f, IsExtHopfIso (R := R) hp.pos q 1 f) :
    (p : R) ∣ a := by
  obtain ⟨u, hu⟩ := (part3 p hp.two_le hp.pos q).1 hex
  have hup : (u : R) ^ p = 1 + (p : R) * a := by rw [← hq, hu]; simp
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp ((u : R) - 1) 1
  have h1 : (p : R) ∣ ((u : R) - 1) ^ p := ⟨a - ((u : R) - 1) * r, by
    rw [sub_add_cancel, one_pow] at hr
    linear_combination -hr + hup⟩
  obtain ⟨b, hb⟩ := hred _ h1
  have hd : (u : R) - 1 ∣ (∑ i ∈ Finset.range p, (u : R) ^ i) - p := by
    have : (∑ i ∈ Finset.range p, (u : R) ^ i) - p = ∑ i ∈ Finset.range p, ((u : R) ^ i - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [this]
    exact Finset.dvd_sum (fun i _ => by simpa using sub_dvd_pow_sub_pow (u : R) 1 i)
  obtain ⟨s, hs⟩ := hd
  have hgeom := geom_sum_mul (u : R) p
  have h2 : (p : R) * (a - p * (b + b * b * s)) = 0 := by
    linear_combination (-1 : R) * hup - hgeom + ((u : R) - 1) * hs +
      ((p : R) + s * ((u : R) - 1 + p * b)) * hb
  exact ⟨b + b * b * s, by linear_combination hnzd _ h2⟩

end OMA.X432381

theorem OMA.solution : type_of% @OMA.S_mo_432381.main := by
  refine ⟨fun R _ m hm ε => OMA.X432381.part1 m hm ε,
    fun R _ m hm ε ε' => OMA.X432381.part2 m hm _ ε ε',
    fun R _ m hm ε => OMA.X432381.part3 m hm _ ε,
    fun k _ p hp hs ε => OMA.X432381.part4 k p hp hs ε,
    fun R _ p hp hnzd hred => ⟨OMA.X432381.part5a p hp hnzd hred, ?_⟩⟩
  intro hnd q hq hex
  exact hnd (OMA.X432381.part5a p hp hnzd hred 1 q (by rw [hq, mul_one]) hex)
