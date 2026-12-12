import OMAStatements.S_mo_229050
import Mathlib

-- Crux: ∀ x y z : Fin 16 → ℚ × ℚ, mul16 (mul16 x y) z = mul16 x (mul16 y z).

open OMA.S_mo_229050
open scoped BigOperators

private theorem qi_assoc (a b c : ℚ × ℚ) :
    qiMul (qiMul a b) c = qiMul a (qiMul b c) := by
  apply Prod.ext <;> dsimp [qiMul] <;> ring

private theorem qi_comm (a b : ℚ × ℚ) : qiMul a b = qiMul b a := by
  apply Prod.ext <;> dsimp [qiMul] <;> ring

@[simp] private theorem qi_zero (a : ℚ × ℚ) : qiMul 0 a = 0 := by
  apply Prod.ext <;> simp [qiMul]

@[simp] private theorem qi_mul_zero (a : ℚ × ℚ) : qiMul a 0 = 0 := by
  rw [qi_comm, qi_zero]

@[simp] private theorem qi_one (a : ℚ × ℚ) : qiMul (1, 0) a = a := by
  apply Prod.ext <;> simp [qiMul]

@[simp] private theorem qi_mul_one (a : ℚ × ℚ) : qiMul a (1, 0) = a := by
  rw [qi_comm, qi_one]

private theorem qi_add (a b c : ℚ × ℚ) :
    qiMul (a + b) c = qiMul a c + qiMul b c := by
  apply Prod.ext <;> simp [qiMul] <;> ring

private theorem qi_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) (c : ℚ × ℚ) :
    qiMul (∑ i ∈ s, f i) c = ∑ i ∈ s, qiMul (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, qi_add, ih]

private theorem qi_sum_right {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) (c : ℚ × ℚ) :
    qiMul c (∑ i ∈ s, f i) = ∑ i ∈ s, qiMul c (f i) := by
  simpa only [qi_comm c] using qi_sum s f c

private def mono (u : Fin 16) (c : ℚ × ℚ) (w : Fin 16) : ℚ × ℚ :=
  if w = u then c else 0

@[simp] private theorem mono_zero (u : Fin 16) : mono u 0 = 0 := by
  funext w
  simp [mono]

private theorem sum_mono (x : Fin 16 → ℚ × ℚ) : (∑ u, mono u (x u)) = x := by
  funext w
  simp [mono, Finset.sum_ite_eq]

private theorem mul_mono (u v : Fin 16) (a b : ℚ × ℚ) :
    mul16 (mono u a) (mono v b) =
      mono (mulBasis16 u v).1 (qiMul (qiMul a b) (mulBasis16 u v).2) := by
  funext w
  simp only [mul16, mono, Pi.zero_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · by_cases h : w = (mulBasis16 u v).1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro j _ hj
      by_cases h : (mulBasis16 u j).1 = w <;> simp [hj, h]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : (mulBasis16 i j).1 = w <;> simp [hi, h]
  · simp

private theorem mul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 16 → ℚ × ℚ)
    (y : Fin 16 → ℚ × ℚ) :
    mul16 (∑ i ∈ s, f i) y = ∑ i ∈ s, mul16 (f i) y := by
  funext w
  simp only [mul16, Finset.sum_apply, qi_sum]
  have distrib (u v : Fin 16) :
      (if (mulBasis16 u v).1 = w then
        ∑ i ∈ s, qiMul (qiMul (f i u) (y v)) (mulBasis16 u v).2 else (0, 0)) =
      ∑ i ∈ s, if (mulBasis16 u v).1 = w then
        qiMul (qiMul (f i u) (y v)) (mulBasis16 u v).2 else (0, 0) := by
    split
    · simp_all
    · change (0 : ℚ × ℚ) = ∑ _ ∈ s, (0 : ℚ × ℚ)
      simp
  simp_rw [distrib]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

private theorem mul_sum_right {ι : Type*} (s : Finset ι) (f : ι → Fin 16 → ℚ × ℚ)
    (x : Fin 16 → ℚ × ℚ) :
    mul16 x (∑ i ∈ s, f i) = ∑ i ∈ s, mul16 x (f i) := by
  funext w
  simp only [mul16, Finset.sum_apply, qi_sum_right s, qi_sum]
  have distrib (u v : Fin 16) :
      (if (mulBasis16 u v).1 = w then
        ∑ i ∈ s, qiMul (qiMul (x u) (f i v)) (mulBasis16 u v).2 else (0, 0)) =
      ∑ i ∈ s, if (mulBasis16 u v).1 = w then
        qiMul (qiMul (x u) (f i v)) (mulBasis16 u v).2 else (0, 0) := by
    split
    · simp_all
    · change (0 : ℚ × ℚ) = ∑ _ ∈ s, (0 : ℚ × ℚ)
      simp
  simp_rw [distrib]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

private def phase (u v : Fin 16) : Fin 5 :=
  if (u.val / 4) % 2 + (v.val / 4) % 2 ≥ 2 ∨ u.val / 8 + v.val / 8 ≥ 2 then 4
  else ⟨(v.val % 4 * ((u.val / 4) % 2 + u.val / 8)) % 4, by omega⟩

private def phaseVal (p : Fin 5) : ℚ × ℚ :=
  if p = 4 then 0 else negIPow p.val

private def phaseProd (p q : Fin 5) : Fin 5 :=
  if p = 4 ∨ q = 4 then 4 else ⟨(p.val + q.val) % 4, by omega⟩

private theorem phase_basis (u v : Fin 16) : phaseVal (phase u v) = (mulBasis16 u v).2 := by
  unfold phase mulBasis16
  dsimp only
  split
  · rename_i h
    simp only [dif_pos h]
    rfl
  · rename_i h
    simp only [dif_neg h]
    dsimp [phaseVal]
    rw [if_neg]
    · simp [negIPow, Nat.mod_mod]
    · intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega

private theorem phase_prod (p q : Fin 5) :
    phaseVal (phaseProd p q) = qiMul (phaseVal p) (phaseVal q) := by
  fin_cases p <;> fin_cases q <;> apply Prod.ext <;>
    norm_num [phaseVal, phaseProd, negIPow, qiMul, Fin.ext_iff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem phase_assoc (u v w : Fin 16) :
    let a := (mulBasis16 u v).1
    let b := (mulBasis16 v w).1
    let c := phaseProd (phase u v) (phase a w)
    let d := phaseProd (phase v w) (phase u b)
    c = d ∧ (c = 4 ∨ (mulBasis16 a w).1 = (mulBasis16 u b).1) := by
  revert v w
  fin_cases u <;> decide

private theorem basis_assoc (u v w : Fin 16) :
    let uv := mulBasis16 u v
    let vw := mulBasis16 v w
    let lhs := mulBasis16 uv.1 w
    let rhs := mulBasis16 u vw.1
    let c := qiMul uv.2 lhs.2
    let d := qiMul vw.2 rhs.2
    c = d ∧ (c = 0 ∨ lhs.1 = rhs.1) := by
  dsimp only
  simp only [← phase_basis, ← phase_prod]
  rcases phase_assoc u v w with ⟨he, hz | hi⟩
  · exact ⟨congrArg phaseVal he, Or.inl (hz ▸ rfl)⟩
  · exact ⟨congrArg phaseVal he, Or.inr hi⟩

private theorem mul_assoc_mono (u v w : Fin 16) (a b c : ℚ × ℚ) :
    mul16 (mul16 (mono u a) (mono v b)) (mono w c) =
      mul16 (mono u a) (mul16 (mono v b) (mono w c)) := by
  simp only [mul_mono]
  have leftGroup (p q : ℚ × ℚ) :
      qiMul (qiMul (qiMul (qiMul a b) p) c) q =
        qiMul (qiMul a (qiMul b c)) (qiMul p q) := by
    simp only [qi_assoc]
    rw [qi_comm p (qiMul c q), qi_assoc c q p, qi_comm q p]
  have rightGroup (p q : ℚ × ℚ) :
      qiMul (qiMul a (qiMul (qiMul b c) p)) q =
        qiMul (qiMul a (qiMul b c)) (qiMul p q) := by
    simp only [qi_assoc]
  rw [leftGroup, rightGroup]
  rcases basis_assoc u v w with ⟨he, hz | hi⟩
  · simp [← he, hz]
  · rw [he, hi]

set_option maxHeartbeats 1000000 in
private theorem mul16_assoc (x y z : Fin 16 → ℚ × ℚ) :
    mul16 (mul16 x y) z = mul16 x (mul16 y z) := by
  suffices he :
      mul16 (mul16 (∑ u, mono u (x u)) (∑ v, mono v (y v))) (∑ w, mono w (z w)) =
        mul16 (∑ u, mono u (x u)) (mul16 (∑ v, mono v (y v)) (∑ w, mono w (z w))) by
    simpa only [sum_mono] using he
  simp only [mul_sum_left, mul_sum_right]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  exact mul_assoc_mono w v u (x w) (y v) (z u)

private theorem qi_add_right (a b c : ℚ × ℚ) :
    qiMul a (b + c) = qiMul a b + qiMul a c := by
  simpa only [qi_comm a] using qi_add b c a

private theorem mul_add_left (x y z : Fin 16 → ℚ × ℚ) :
    mul16 (x + y) z = mul16 x z + mul16 y z := by
  funext w
  simp only [mul16, Pi.add_apply, qi_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split
  · rfl
  · change (0 : ℚ × ℚ) = 0 + 0
    simp

private theorem mul_add_right (x y z : Fin 16 → ℚ × ℚ) :
    mul16 x (y + z) = mul16 x y + mul16 x z := by
  funext w
  simp only [mul16, Pi.add_apply, qi_add_right, qi_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split
  · rfl
  · change (0 : ℚ × ℚ) = 0 + 0
    simp

private theorem smul_mono (a : ℚ × ℚ) (u : Fin 16) (b : ℚ × ℚ) :
    smul16 a (mono u b) = mono u (qiMul a b) := by
  funext w
  by_cases h : w = u <;> simp [smul16, mono, h]

private theorem smul16_add (a : ℚ × ℚ) (x y : Fin 16 → ℚ × ℚ) :
    smul16 a (x + y) = smul16 a x + smul16 a y := by
  funext w
  exact qi_add_right a (x w) (y w)

private theorem one_eq : one16 = mono 0 (1, 0) := by
  funext w
  simp only [one16, mono, Fin.ext_iff, Fin.val_zero]
  rfl

private theorem unit_left (u : Fin 16) : mulBasis16 0 u = (u, (1, 0)) := by
  fin_cases u <;> rfl

private theorem unit_right (u : Fin 16) : mulBasis16 u 0 = (u, (1, 0)) := by
  fin_cases u <;> rfl

private theorem mul16_unit (x : Fin 16 → ℚ × ℚ) :
    mul16 one16 x = x ∧ mul16 x one16 = x := by
  have h₁ : mul16 one16 (∑ u, mono u (x u)) = ∑ u, mono u (x u) := by
    simp [one_eq, mul_sum_right, mul_mono, unit_left]
  have h₂ : mul16 (∑ u, mono u (x u)) one16 = ∑ u, mono u (x u) := by
    simp [one_eq, mul_sum_left, mul_mono, unit_right]
  simpa only [sum_mono] using And.intro h₁ h₂

private theorem u00 : U16 0 0 = mono 1 (1, 0) := by
  funext w
  simp [U16, mono, Fin.ext_iff]
  rfl

private theorem u01 : U16 0 1 = mono 4 (1, 0) := by
  funext w
  simp [U16, mono, Fin.ext_iff]
  rfl

private theorem u10 : U16 1 0 = mono 8 (1, 0) := by
  funext w
  simp [U16, mono, Fin.ext_iff]
  rfl

private theorem u11 : U16 1 1 = mono 3 (1, 0) + mono 15 (0, 1) := by
  funext w
  simp only [U16, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, false_and, if_false,
    mono, Fin.ext_iff, Pi.add_apply]
  change (if w.val = 3 then (1, 0) else if w.val = 15 then (0, 1) else (0, 0)) =
    (if w.val = 3 then (1, 0) else 0) + (if w.val = 15 then (0, 1) else 0)
  split_ifs <;> simp_all

private theorem su00 : SU16 0 0 = U16 1 1 := rfl
private theorem su01 : SU16 0 1 = mono 4 (0, 1) := by
  change smul16 (0, 1) (U16 0 1) = _
  rw [u01, smul_mono, qi_mul_one]

private theorem su10 : SU16 1 0 = mono 8 (0, -1) := by
  change smul16 (0, -1) (U16 1 0) = _
  rw [u10, smul_mono, qi_mul_one]

private theorem su11 : SU16 1 1 = U16 0 0 := rfl

private theorem prod_ad : mul16 (U16 0 0) (U16 1 1) =
    mono 0 (1, 0) + mono 12 (0, 1) := by
  simp only [u00, u11, mul_add_right, mul_mono, qi_one, qi_mul_one]
  change mono 0 (1, 0) + mono 12 (qiMul (0, 1) (1, 0)) = _
  rw [qi_mul_one]

private theorem prod_da : mul16 (U16 1 1) (U16 0 0) =
    mono 0 (1, 0) + mono 12 (0, -1) := by
  simp only [u00, u11, mul_add_left, mul_mono, qi_one, qi_mul_one]
  change mono 0 (1, 0) + mono 12 (qiMul (0, 1) (-1, 0)) = _
  congr 2
  apply Prod.ext <;> norm_num [qiMul]

private theorem prod_ba : mul16 (U16 0 1) (U16 0 0) = mono 5 (0, -1) := by
  simp only [u00, u01, mul_mono, qi_one]
  rfl

private theorem prod_bc : mul16 (U16 0 1) (U16 1 0) = mono 12 (1, 0) := by
  simp only [u01, u10, mul_mono, qi_one]
  rfl

private theorem prod_dc : mul16 (U16 1 1) (U16 1 0) = mono 11 (1, 0) := by
  simp only [u11, u10, mul_add_left, mul_mono, qi_one, qi_mul_one]
  change mono 11 (1, 0) + mono 0 (qiMul (0, 1) 0) = _
  simp

private theorem prod_bd : mul16 (U16 0 1) (U16 1 1) = mono 7 (0, 1) := by
  simp only [u11, u01, mul_add_right, mul_mono, qi_one]
  change mono 7 (0, 1) + mono 0 (qiMul (0, 1) 0) = _
  simp

private theorem finite_relations :
    mul16 (U16 0 0) (U16 0 1) = smul16 (0, 1) (mul16 (U16 0 1) (U16 0 0)) ∧
    mul16 (U16 0 0) (U16 1 0) = smul16 (0, 1) (mul16 (U16 1 0) (U16 0 0)) ∧
    mul16 (U16 0 1) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 0 1)) ∧
    mul16 (U16 1 0) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 1 0)) ∧
    mul16 (U16 0 1) (U16 1 0) = mul16 (U16 1 0) (U16 0 1) ∧
    mul16 (U16 0 0) (U16 1 1) - mul16 (U16 1 1) (U16 0 0) =
      smul16 (0, 2) (mul16 (U16 0 1) (U16 1 0)) ∧
    mul16 (U16 0 0) (U16 1 1) - smul16 (0, 1) (mul16 (U16 0 1) (U16 1 0)) = one16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [prod_ad, prod_da, prod_bc, prod_ba, prod_dc, prod_bd, one_eq, u00, u01, u10, u11,
      mul_add_left, mul_add_right, mul_mono, qi_one, qi_mul_one, smul16_add, smul_mono]
  all_goals
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, mono, Fin.ext_iff]
    norm_num [mulBasis16, negIPow, qiMul] <;>
      split_ifs <;> apply Prod.ext <;> norm_num

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

private theorem finite_inverse_left (i j : Fin 2) :
    (∑ k : Fin 2, mul16 (SU16 i k) (U16 k j)) = if i = j then one16 else 0 := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [Fin.sum_univ_two, su00, su01, su10, su11, prod_ad, prod_da,
      prod_ba, prod_bc, prod_dc, prod_bd, one_eq, u00, u01, u10, u11, mul_add_left,
      mul_add_right, mul_mono, qi_one, qi_mul_one,
      if_pos (rfl : (0 : Fin 2) = 0), if_pos (rfl : (1 : Fin 2) = 1),
      if_neg (by decide : (0 : Fin 2) ≠ 1), if_neg (by decide : (1 : Fin 2) ≠ 0)]
  all_goals
    funext w
    simp only [mono, Pi.add_apply, Pi.zero_apply, Fin.ext_iff]
    norm_num [mulBasis16, negIPow, qiMul] <;>
      (try simp only [mono, Pi.zero_apply, Fin.ext_iff, Fin.val_zero]) <;>
      split_ifs <;> apply Prod.ext <;> norm_num [*]

private theorem finite_inverse_right (i j : Fin 2) :
    (∑ k : Fin 2, mul16 (U16 i k) (SU16 k j)) = if i = j then one16 else 0 := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [Fin.sum_univ_two, su00, su01, su10, su11, prod_ad, prod_da,
      prod_ba, prod_bc, prod_dc, prod_bd, one_eq, u00, u01, u10, u11, mul_add_left,
      mul_add_right, mul_mono, qi_one, qi_mul_one,
      if_pos (rfl : (0 : Fin 2) = 0), if_pos (rfl : (1 : Fin 2) = 1),
      if_neg (by decide : (0 : Fin 2) ≠ 1), if_neg (by decide : (1 : Fin 2) ≠ 0)]
  all_goals
    funext w
    simp only [mono, Pi.add_apply, Pi.zero_apply, Fin.ext_iff]
    norm_num [mulBasis16, negIPow, qiMul] <;>
      (try simp only [mono, Pi.zero_apply, Fin.ext_iff, Fin.val_zero]) <;>
      split_ifs <;> apply Prod.ext <;> norm_num [*]

private theorem finite_no_haar :
    ¬ ∃ h : (Fin 16 → ℚ × ℚ) → ℚ × ℚ,
      (∀ x y, h (x + y) = h x + h y) ∧
      (∀ c x, h (smul16 c x) = qiMul c (h x)) ∧
      h one16 = (1, 0) ∧
      smul16 (h (mul16 (U16 0 0) (U16 1 0))) (mul16 (U16 0 1) (U16 0 0)) +
        smul16 (h (mul16 (U16 0 0) (U16 1 1))) (mul16 (U16 0 1) (U16 1 0)) +
        smul16 (h (mul16 (U16 0 1) (U16 1 0))) (mul16 (U16 1 1) (U16 0 0)) +
        smul16 (h (mul16 (U16 0 1) (U16 1 1))) (mul16 (U16 1 1) (U16 1 0)) =
        smul16 (h (mul16 (U16 0 1) (U16 1 0))) one16 := by
  rintro ⟨h, hadd, hscalar, h1, he⟩
  have det := finite_relations.2.2.2.2.2.2
  have ad : mul16 (U16 0 0) (U16 1 1) =
      one16 + smul16 (0, 1) (mul16 (U16 0 1) (U16 1 0)) := by
    rw [← det]
    abel
  have hh : h (mul16 (U16 0 0) (U16 1 1)) =
      (1, 0) + qiMul (0, 1) (h (mul16 (U16 0 1) (U16 1 0))) := by
    rw [ad, hadd, h1, hscalar]
  have hc := congrArg Prod.fst (congrFun he (12 : Fin 16))
  simp only [hh, prod_ba, prod_bc, prod_da, prod_dc, one_eq, Pi.add_apply, smul16, mono] at hc
  norm_num [qiMul, Fin.ext_iff] at hc

private theorem qybe {K : Type*} [CommRing K] (q p : K) (h : q * p = 1) :
    satisfiesQYBE (jimboR q p) := by
  intro i j k r s t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> fin_cases s <;>
    fin_cases t <;> simp [Fin.sum_univ_two, jimboR]
  all_goals first
    | solve | ring
    | solve | linear_combination (p - q) * h
    | linear_combination (q - p) * h

private theorem map_left {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (c : K) (x : H) : algebraMap K H c * x = c • x := (Algebra.smul_def c x).symm

private theorem map_right {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (c : K) (x : H) : x * algebraMap K H c = c • x :=
  (Algebra.commutes c x).symm.trans (map_left c x)

private theorem rtt_iff {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q p : K) (hinv : q * p = 1) (U : Fin 2 → Fin 2 → H) :
    satisfiesRTT (jimboR q p) U ↔ satisfiesManinOq q p U := by
  have inv' : p * q = 1 := by simpa [mul_comm] using hinv
  have cancel (x y : H) (h : p • x = y) : x = q • y := by
    rw [← h, smul_smul, hinv, one_smul]
  have cancel' (x y : H) (h : x = q • y) : p • x = y := by
    rw [h, smul_smul, inv', one_smul]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_left]
      apply cancel
      simpa [satisfiesRTT, Fin.sum_univ_two, jimboR, map_left, map_right] using h 0 0 0 1
    · rw [map_left]
      apply cancel
      symm
      simpa [satisfiesRTT, Fin.sum_univ_two, jimboR, map_left, map_right] using h 1 0 0 0
    · rw [map_left]
      apply cancel
      symm
      simpa [satisfiesRTT, Fin.sum_univ_two, jimboR, map_left, map_right] using h 1 0 1 1
    · rw [map_left]
      apply cancel
      simpa [satisfiesRTT, Fin.sum_univ_two, jimboR, map_left, map_right] using h 1 1 0 1
    · symm
      simpa [satisfiesRTT, Fin.sum_univ_two, jimboR, map_left, map_right] using h 1 0 0 1
    · rw [map_left]
      have he : U 1 1 * U 0 0 = (p - q) • (U 0 1 * U 1 0) + U 0 0 * U 1 1 := by
        simpa [satisfiesRTT, Fin.sum_univ_two, jimboR, map_left, map_right] using h 1 0 1 0
      rw [he]
      module
  · rintro ⟨hab, hac, hbd, hcd, hbc, had⟩
    simp only [map_left] at hab hac hbd hcd had
    have hab' := cancel' _ _ hab
    have hac' := cancel' _ _ hac
    have hbd' := cancel' _ _ hbd
    have hcd' := cancel' _ _ hcd
    have had' : U 0 0 * U 1 1 = U 1 1 * U 0 0 + (q - p) • (U 0 1 * U 1 0) := by
      rw [← had]
      abel
    intro i j r s
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_two, jimboR, map_left, map_right]
    all_goals first
      | assumption
      | symm; assumption
      | rw [hab]; module
      | rw [hac]; module
      | rw [hbd]; module
      | rw [hcd]; module
      | rw [← hbc, had']; module
      | rw [had']; module
      | rw [hbc]; abel

private def adjoint {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q p : K) (U : Fin 2 → Fin 2 → H) (i j : Fin 2) : H :=
  if i = 0 ∧ j = 0 then U 1 1
  else if i = 0 ∧ j = 1 then algebraMap K H (-p) * U 0 1
  else if i = 1 ∧ j = 0 then algebraMap K H (-q) * U 1 0
  else U 0 0

private theorem determinant {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q p : K) (hinv : q * p = 1) (U : Fin 2 → Fin 2 → H)
    (h : satisfiesManinOq q p U) :
    (∀ i j, qDet q U * U i j = U i j * qDet q U) ∧
      (qDet q U = 1 →
        (∀ i j, (∑ k, adjoint q p U i k * U k j) = if i = j then 1 else 0) ∧
        (∀ i j, (∑ k, U i k * adjoint q p U k j) = if i = j then 1 else 0)) := by
  let a := U 0 0
  let b := U 0 1
  let c := U 1 0
  let d := U 1 1
  obtain ⟨hab, hac, hbd, hcd, hbc, had⟩ := h
  simp only [map_left] at hab hac hbd hcd had
  change a * b = q • (b * a) at hab
  change a * c = q • (c * a) at hac
  change b * d = q • (d * b) at hbd
  change c * d = q • (d * c) at hcd
  change b * c = c * b at hbc
  change a * d - d * a = (q - p) • (b * c) at had
  have hpq : p * q = 1 := by simpa only [mul_comm p q] using hinv
  have cancel (x y : H) (hxy : x = q • y) : p • x = y := by
    rw [hxy, smul_smul, hpq, one_smul]
  have D : qDet q U = a * d - q • (b * c) := map_left q (b * c) ▸ rfl
  have D' : qDet q U = d * a - p • (b * c) := by
    have h' : a * d = d * a + (q - p) • (b * c) := by rw [← had]; abel
    rw [D, h']
    module
  have hQa : a * (b * c) = q • (q • ((b * c) * a)) := by
    calc
      a * (b * c) = (a * b) * c := (mul_assoc _ _ _).symm
      _ = q • (b * (a * c)) := by rw [hab, Algebra.smul_mul_assoc, mul_assoc]
      _ = _ := by rw [hac, Algebra.mul_smul_comm, ← mul_assoc]
  have hQd : (b * c) * d = q • (q • (d * (b * c))) := by
    calc
      (b * c) * d = b * (c * d) := mul_assoc _ _ _
      _ = q • ((b * d) * c) := by rw [hcd, Algebra.mul_smul_comm, ← mul_assoc]
      _ = _ := by rw [hbd, Algebra.smul_mul_assoc, mul_assoc]
  have haxd (x : H) (hax : a * x = q • (x * a)) (hxd : x * d = q • (d * x)) :
      (a * d) * x = x * (a * d) := by
    calc
      (a * d) * x = a * (d * x) := mul_assoc _ _ _
      _ = p • ((a * x) * d) := by rw [← cancel _ _ hxd, Algebra.mul_smul_comm, ← mul_assoc]
      _ = _ := by
        rw [hax, Algebra.smul_mul_assoc, smul_smul, hpq, one_smul, mul_assoc]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · change qDet q U * a = a * qDet q U
      conv_lhs => rw [D]
      conv_rhs => rw [D']
      rw [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hQa,
        smul_smul p q, hpq, one_smul, mul_assoc]
    · change qDet q U * b = b * qDet q U
      rw [D, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, haxd b hab hbd]
      congr 2
      exact (mul_assoc b c b).trans (congrArg (b * ·) hbc.symm)
    · change qDet q U * c = c * qDet q U
      rw [D, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, haxd c hac hcd]
      congr 2
      exact (congrArg (· * c) hbc).trans (mul_assoc c b c)
    · change qDet q U * d = d * qDet q U
      conv_lhs => rw [D']
      conv_rhs => rw [D]
      rw [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hQd,
        smul_smul p q, hpq, one_smul, mul_assoc]
  · intro hd
    have hd₀ : a * d - q • (b * c) = 1 := D.symm.trans hd
    have hd₁ : d * a - p • (b * c) = 1 := D'.symm.trans hd
    have hab' := cancel _ _ hab
    have hbd' := cancel _ _ hbd
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, adjoint, map_left, Algebra.smul_mul_assoc, neg_smul]
      · change d * a + -(p • (b * c)) = 1
        simpa only [sub_eq_add_neg] using hd₁
      · change d * b + -(p • (b * d)) = 0
        rw [hbd', add_neg_cancel]
      · change -(q • (c * a)) + a * c = 0
        rw [hac, neg_add_cancel]
      · change -(q • (c * b)) + a * d = 1
        simpa only [sub_eq_add_neg, add_comm, hbc] using hd₀
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, adjoint, map_left, Algebra.mul_smul_comm, neg_smul]
      · change a * d + -(q • (b * c)) = 1
        simpa only [sub_eq_add_neg] using hd₀
      · change -(p • (a * b)) + b * a = 0
        rw [hab', neg_add_cancel]
      · change c * d + -(q • (d * c)) = 0
        rw [hcd, add_neg_cancel]
      · change -(p • (c * b)) + d * a = 1
        simpa only [sub_eq_add_neg, add_comm, hbc] using hd₁

private theorem haar_constraint {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q p : K) (hinv : q * p = 1) (U : Fin 2 → Fin 2 → H) (h : H → K)
    (hrt : satisfiesRTT (jimboR q p) U) (hd : qDet q U = 1)
    (ha : ∀ x y, h (x + y) = h x + h y)
    (hs : ∀ c x, h (algebraMap K H c * x) = c * h x) (h1 : h 1 = 1)
    (hh : algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
      algebraMap K H (h (U 0 0 * U 1 1)) * (U 0 1 * U 1 0) +
      algebraMap K H (h (U 0 1 * U 1 0)) * (U 1 1 * U 0 0) +
      algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0) =
      algebraMap K H (h (U 0 1 * U 1 0)))
    (hi : ∀ c0 c1 c2 c3 : K,
      algebraMap K H c0 + algebraMap K H c1 * (U 0 1 * U 0 0) +
        algebraMap K H c2 * (U 0 1 * U 1 0) +
        algebraMap K H c3 * (U 1 1 * U 1 0) = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) :
    (q + p) * h (U 0 1 * U 1 0) = -1 := by
  obtain ⟨_, _, _, _, _, had⟩ := (rtt_iff q p hinv U).mp hrt
  let a := U 0 0
  let b := U 0 1
  let c := U 1 0
  let d := U 1 1
  change a * d - d * a = algebraMap K H (q - p) * (b * c) at had
  have hda : d * a = a * d - algebraMap K H (q - p) * (b * c) := by
    rw [← had]
    abel
  change a * d - algebraMap K H q * (b * c) = 1 at hd
  have ad : a * d = 1 + algebraMap K H q * (b * c) := by
    rw [← hd]
    abel
  have da : d * a = 1 + algebraMap K H p * (b * c) := by
    rw [hda, ad, map_sub, sub_mul]
    abel
  let m := h (b * c)
  have h_ad : h (a * d) = 1 + q * m := by rw [ad, ha, h1, hs]
  change algebraMap K H (h (a * c)) * (b * a) +
    algebraMap K H (h (a * d)) * (b * c) +
    algebraMap K H m * (d * a) +
    algebraMap K H (h (b * d)) * (d * c) = algebraMap K H m at hh
  rw [da, mul_add, mul_one, ← mul_assoc (algebraMap K H m) (algebraMap K H p), ← map_mul] at hh
  have hz : algebraMap K H 0 + algebraMap K H (h (a * c)) * (b * a) +
      algebraMap K H (h (a * d) + m * p) * (b * c) +
      algebraMap K H (h (b * d)) * (d * c) = 0 := by
    rw [map_zero, zero_add, map_add, add_mul]
    linear_combination (norm := abel) hh
  have he := (hi _ _ _ _ hz).2.2.1
  rw [h_ad] at he
  linear_combination he

private theorem mat_map_left {K A B ι : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] [Fintype ι]
    (f : A →ₗ[K] B) (P : Matrix ι ι K) (X : Matrix ι ι A) :
    ((P.map (algebraMap K A)) * X).map f = P.map (algebraMap K B) * X.map f := by
  ext i j
  simp [Matrix.mul_apply, map_left]

private theorem mat_map_right {K A B ι : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] [Fintype ι]
    (f : A →ₗ[K] B) (P : Matrix ι ι K) (X : Matrix ι ι A) :
    (X * P.map (algebraMap K A)).map f = X.map f * P.map (algebraMap K B) := by
  ext i j
  simp [Matrix.mul_apply, map_right]

private theorem haar_projection {K H : Type*} [CommRing K] [Ring H] [Algebra K H] (d : ℕ)
    (U : Fin d → Fin d → H) (S : H → H) (h : H → K)
    (hc : isMatrixCorepWithAntipode (K := K) U S)
    (hh : isNormalizedRightHaarOn U S h)
    (P : Fin d → Fin d → K) (hp : isInvariantProj U P) :
    ∃ Q : Fin d → Fin d → K, isIntertwinerProj U P Q := by
  rcases hc with ⟨hsadd, hsscal, hvu, huv⟩
  rcases hh with ⟨hhadd, hhscal, hh1, hhaar⟩
  rcases hp with ⟨_, hinv⟩
  let SL : H →ₗ[K] H :=
    { toFun := S
      map_add' := hsadd
      map_smul' := by
        intro c x
        simpa only [RingHom.id_apply, Algebra.smul_def] using hsscal c x }
  let hL : H →ₗ[K] K :=
    { toFun := h
      map_add' := hhadd
      map_smul' := by
        intro c x
        simpa only [RingHom.id_apply, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
          using hhscal c x }
  let M : Matrix (Fin d) (Fin d) H := U
  let V := M.map SL
  let T : Matrix (Fin d) (Fin d) K := P
  let C := T.map (algebraMap K H)
  have hVU : V * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hvu i j
  have hUV : M * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact huv i j
  have hMC : M * C = C * M * C := by
    ext i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun s r => C i r * M r s * C s j)]
    exact hinv i j
  have hVC : V * C = C * V * C := by
    have he := congrArg (fun X : Matrix (Fin d) (Fin d) H => X.map SL) hMC
    unfold C at he ⊢
    rw [mat_map_right, mat_map_right, mat_map_left] at he
    exact he
  let A := V * C * M
  let Q := A.map hL
  have hAC : A * C = C := calc
    A * C = V * (C * M * C) := by simp only [A, mul_assoc]
    _ = V * (M * C) := by rw [← hMC]
    _ = C := by rw [← mul_assoc, hVU, one_mul]
  have hCA : C * A = A := calc
    C * A = (C * V * C) * M := by simp only [A, mul_assoc]
    _ = A := by rw [← hVC]
  have hQT : Q * T = T := by
    have he := congrArg (fun X : Matrix (Fin d) (Fin d) H => X.map hL) hAC
    change (A * T.map (algebraMap K H)).map hL = (T.map (algebraMap K H)).map hL at he
    rw [mat_map_right] at he
    have hcast (c : K) : h (algebraMap K H c) = c := by
      simpa only [mul_one, hh1] using hhscal c 1
    simpa [Q, Matrix.map_map, Algebra.algebraMap_self, Function.comp_def, hL, hcast] using he
  have hTQ : T * Q = Q := by
    have he := congrArg (fun X : Matrix (Fin d) (Fin d) H => X.map hL) hCA
    change (T.map (algebraMap K H) * A).map hL = Q at he
    rw [mat_map_left] at he
    simpa [Q, Algebra.algebraMap_self] using he
  have hQQ : Q * Q = Q := calc
    Q * Q = Q * (T * Q) := by rw [hTQ]
    _ = Q := by rw [← mul_assoc, hQT, hTQ]
  let E (r s : Fin d) : Matrix (Fin d) (Fin d) H :=
    fun i j => algebraMap K H (h (V i r * M s j))
  have hE (r s : Fin d) : V * E r s * M = E r s := by
    ext i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [E, map_right, Algebra.smul_mul_assoc, ← map_left]
    exact hhaar i r s j
  have cE (r s : Fin d) : M * E r s = E r s * M := calc
    M * E r s = M * (V * E r s * M) := congrArg (M * ·) (hE r s).symm
    _ = E r s * M := by rw [← mul_assoc M, ← mul_assoc M, hUV, one_mul]
  have qentry (i j : Fin d) : Q i j = ∑ r, ∑ s, P r s * h (V i r * M s j) := by
    change hL ((V * C * M) i j) = _
    simp only [Matrix.mul_apply, Finset.sum_mul]
    change hL (∑ s, ∑ r, (V i r * algebraMap K H (P r s)) * M s j) = _
    simp only [map_sum, map_right, Algebra.smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    rfl
  have qexpand : Q.map (algebraMap K H) = ∑ r, ∑ s, P r s • E r s := by
    ext i j
    change algebraMap K H (Q i j) = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, qentry, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    exact (Algebra.smul_def (P r s) (E r s i j)).symm
  have hinter : M * Q.map (algebraMap K H) = Q.map (algebraMap K H) * M := by
    rw [qexpand]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, cE]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact congrFun (congrFun hQQ i) j
  · intro i j
    exact congrFun (congrFun hQT i) j
  · intro i j
    exact congrFun (congrFun hTQ i) j
  · intro i j
    exact congrFun (congrFun hinter i) j

private theorem fin4_cases (g : Fin 4) : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by
  fin_cases g <;> decide

private theorem c4_at_zero (i j : Fin 2) :
    U_C4 i j 0 = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem c4_at_one (i j : Fin 2) :
    U_C4 i j 1 = if i = j then 0 else if i = 0 then -1 else 1 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem c4_at_two (i j : Fin 2) :
    U_C4 i j 2 = if i = j then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem c4_at_three (i j : Fin 2) :
    U_C4 i j 3 = if i = j then 0 else if i = 0 then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem c4_transpose (i j : Fin 2) : S_C4 (U_C4 i j) = U_C4 j i := by
  funext g
  fin_cases i <;> fin_cases j <;> fin_cases g <;> rfl

private def c4Mean (a r s b : Fin 2) : ℚ :=
  if a = r ∧ s = b then 1 / 2
  else if a ≠ r ∧ s ≠ b then (if a = s then -1 / 2 else 1 / 2)
  else 0

private theorem c4_mean (a r s b : Fin 2) :
    haar_C4 (S_C4 (U_C4 a r) * U_C4 s b) = c4Mean a r s b := by
  fin_cases a <;> fin_cases r <;> fin_cases s <;> fin_cases b <;>
    norm_num [c4Mean, haar_C4, U_C4, S_C4, Pi.mul_apply, Fin.ext_iff]

set_option maxHeartbeats 1000000 in
private theorem c4_example :
    (∀ i j : Fin 2, U_C4 i j ≠ 0) ∧
      satisfiesRTT (jimboR (1 : ℚ) 1) U_C4 ∧
      qDet (1 : ℚ) U_C4 = 1 ∧
      isMatrixCorepWithAntipode (K := ℚ) U_C4 S_C4 ∧
      isNormalizedRightHaarOn U_C4 S_C4 haar_C4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · have h := congrFun he (0 : Fin 4)
      norm_num [U_C4, Pi.zero_apply] at h
    · have h := congrFun he (1 : Fin 4)
      norm_num [U_C4, Pi.zero_apply] at h
    · have h := congrFun he (1 : Fin 4)
      norm_num [U_C4, Pi.zero_apply] at h
    · have h := congrFun he (0 : Fin 4)
      norm_num [U_C4, Pi.zero_apply] at h
  · have hm : satisfiesManinOq (1 : ℚ) 1 U_C4 := by
      simp [satisfiesManinOq, mul_comm]
    exact (rtt_iff (1 : ℚ) 1 (one_mul 1) U_C4).mpr hm
  · funext g
    fin_cases g <;>
      norm_num [qDet, U_C4, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Fin.ext_iff]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      rfl
    · intro c x
      rfl
    · intro i j
      simp_rw [c4_transpose]
      funext g
      rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        norm_num [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply,
          c4_at_zero, c4_at_one, c4_at_two, c4_at_three]
    · intro i j
      simp_rw [c4_transpose]
      funext g
      rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        norm_num [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply,
          c4_at_zero, c4_at_one, c4_at_two, c4_at_three]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [haar_C4, Pi.add_apply]
      ring
    · intro c x
      simp only [haar_C4, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      ring
    · norm_num [haar_C4, Pi.one_apply]
    · intro i r s j
      simp_rw [c4_mean, c4_transpose]
      funext g
      rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;>
        rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        norm_num [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply, Pi.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, c4Mean,
          c4_at_zero, c4_at_one, c4_at_two, c4_at_three]

theorem OMA.solution : type_of% @OMA.S_mo_229050.main := by
  refine ⟨?_, ?_, ?_, c4_example, ?_, ?_⟩
  · intro K _ q p hinv
    exact qybe q p hinv
  · intro K H _ _ _ q p hinv U
    have he := rtt_iff q p hinv U
    exact ⟨he, fun h => determinant q p hinv U (he.mp h)⟩
  · intro K H _ _ _ d U S h hc hh P hp
    exact haar_projection d U S h hc hh P hp
  · intro K H _ _ _ q p hinv U h hr hd ha hs h1 hh hi
    exact haar_constraint q p hinv U h hr hd ha hs h1 hh hi
  · refine ⟨mul16_assoc, mul16_unit, ?_⟩
    rcases finite_relations with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, finite_inverse_left, finite_inverse_right, finite_no_haar⟩
