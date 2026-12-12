import OMAStatements.S_mo_163340

namespace OMA.P_mo_163340

open OMA.S_mo_163340

private theorem sumRange_add (h1 h2 : Nat → Int) :
    ∀ m : Nat, sumRange m h1 + sumRange m h2 = sumRange m (fun i => h1 i + h2 i)
  | 0 => by simp only [sumRange]; omega
  | k + 1 => by
      simp only [sumRange]
      have ih := sumRange_add h1 h2 k
      omega

private theorem sumRange_scale (c : Int) (h : Nat → Int) :
    ∀ m : Nat, sumRange m (fun i => c * h i) = c * sumRange m h
  | 0 => by simp only [sumRange, Int.mul_zero]
  | k + 1 => by
      simp only [sumRange]
      rw [sumRange_scale c h k, Int.mul_add]

private theorem sumRange_zero_of (h : Nat → Int) :
    ∀ m : Nat, (∀ i, i < m → h i = 0) → sumRange m h = 0
  | 0, _ => rfl
  | k + 1, hz => by
      simp only [sumRange]
      have ih := sumRange_zero_of h k (fun i hi => hz i (Nat.lt_succ_of_lt hi))
      have hk := hz k (Nat.lt_succ_self k)
      omega

private theorem sumRange_congr {h1 h2 : Nat → Int} :
    ∀ m : Nat, (∀ i, i < m → h1 i = h2 i) → sumRange m h1 = sumRange m h2
  | 0, _ => rfl
  | k + 1, h => by
      simp only [sumRange]
      rw [sumRange_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumRange_split (h : Nat → Int) (a : Nat) :
    ∀ b : Nat, sumRange (a + b) h = sumRange a h + sumRange b (fun i => h (a + i))
  | 0 => by simp only [sumRange, Nat.add_zero]; omega
  | k + 1 => by
      have ih := sumRange_split h a k
      change sumRange (a + k) h + h (a + k) =
        sumRange a h + (sumRange k (fun i => h (a + i)) + h (a + k))
      omega

private theorem sumRange_single (h : Nat → Int) (j : Nat) :
    ∀ m : Nat, j < m → (∀ i, i < m → i ≠ j → h i = 0) → sumRange m h = h j
  | 0, hj, _ => by omega
  | k + 1, hj, hz => by
      simp only [sumRange]
      by_cases hjk : j = k
      · subst hjk
        have h0 := sumRange_zero_of h j (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega))
        omega
      · have ih := sumRange_single h j k (by omega)
          (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
        have hk := hz k (Nat.lt_succ_self k) (by omega)
        omega

private theorem sumRange_red_shift (d s αp1 β : Nat) (hbal : αp1 + β = s + 1)
    (f : Nat → Int) (hf0 : f 0 = 0) :
    sumRange (d + s + 1) (fun a =>
      if αp1 ≤ a + 1 ∧ β ≤ d + s - a then f (a + 1 - αp1) else 0) =
    sumRange (d + 1) f := by
  let g : Nat → Int := fun a => if αp1 ≤ a + 1 ∧ β ≤ d + s - a then f (a + 1 - αp1) else 0
  change sumRange (d + s + 1) g = sumRange (d + 1) f
  cases αp1 with
  | zero =>
      have hsp1 : sumRange (d + (s + 1)) g = sumRange d g + sumRange (s + 1) (fun i => g (d + i)) :=
        sumRange_split g d (s + 1)
      have hlen : d + (s + 1) = d + s + 1 := by omega
      rw [hlen] at hsp1
      have htail : sumRange (s + 1) (fun i => g (d + i)) = 0 := by
        apply sumRange_zero_of
        intro i _
        dsimp only [g]
        rw [if_neg (by omega)]
      have hmain : sumRange d g = sumRange d (fun a => f (a + 1)) := by
        apply sumRange_congr
        intro a ha
        dsimp only [g]
        rw [if_pos (by omega)]
        simp only [Nat.sub_zero]
      have hshift : sumRange (1 + d) f = sumRange 1 f + sumRange d (fun i => f (1 + i)) :=
        sumRange_split f 1 d
      have h1d : 1 + d = d + 1 := by omega
      rw [h1d] at hshift
      have h1 : sumRange 1 f = 0 := by
        change 0 + f 0 = 0; rw [hf0]; omega
      have h1i : sumRange d (fun i => f (1 + i)) = sumRange d (fun a => f (a + 1)) := by
        apply sumRange_congr
        intro i _
        have heq : 1 + i = i + 1 := by omega
        rw [heq]
      rw [hsp1, htail, hmain, hshift, h1, h1i]
      omega
  | succ c =>
      have hsp1 : sumRange ((c + (d + 1)) + β) g =
          sumRange (c + (d + 1)) g + sumRange β (fun i => g (c + (d + 1) + i)) :=
        sumRange_split g (c + (d + 1)) β
      have hlen : c + (d + 1) + β = d + s + 1 := by omega
      rw [hlen] at hsp1
      have hsp2 : sumRange (c + (d + 1)) g =
          sumRange c g + sumRange (d + 1) (fun i => g (c + i)) :=
        sumRange_split g c (d + 1)
      have hleft : sumRange c g = 0 := by
        apply sumRange_zero_of
        intro a ha
        dsimp only [g]
        rw [if_neg (by omega)]
      have hright : sumRange β (fun i => g (c + (d + 1) + i)) = 0 := by
        apply sumRange_zero_of
        intro i _
        dsimp only [g]
        rw [if_neg (by omega)]
      have hmid : sumRange (d + 1) (fun i => g (c + i)) = sumRange (d + 1) f := by
        apply sumRange_congr
        intro i hi
        dsimp only [g]
        rw [if_pos (by omega)]
        have heq : c + i + 1 - (c + 1) = i := by omega
        rw [heq]
      rw [hsp1, hsp2, hleft, hright, hmid]
      omega

private theorem sumRange_blue_shift (d s γ δp1 : Nat) (hbal : γ + δp1 = s + 1)
    (f : Nat → Int) (hfd : f d = 0) :
    sumRange (d + s + 1) (fun a =>
      if γ ≤ a ∧ δp1 ≤ d + s - a + 1 then f (a - γ) else 0) =
    sumRange (d + 1) f := by
  let g : Nat → Int := fun a => if γ ≤ a ∧ δp1 ≤ d + s - a + 1 then f (a - γ) else 0
  change sumRange (d + s + 1) g = sumRange (d + 1) f
  cases δp1 with
  | zero =>
      have hsp1 : sumRange (γ + d) g = sumRange γ g + sumRange d (fun i => g (γ + i)) :=
        sumRange_split g γ d
      have hlen : γ + d = d + s + 1 := by omega
      rw [hlen] at hsp1
      have hleft : sumRange γ g = 0 := by
        apply sumRange_zero_of
        intro a ha
        dsimp only [g]
        rw [if_neg (by omega)]
      have hmid : sumRange d (fun i => g (γ + i)) = sumRange d f := by
        apply sumRange_congr
        intro i hi
        dsimp only [g]
        rw [if_pos (by omega)]
        have heq : γ + i - γ = i := by omega
        rw [heq]
      have hd1 : sumRange (d + 1) f = sumRange d f := by
        simp only [sumRange, hfd]; omega
      rw [hsp1, hleft, hmid, hd1]
      omega
  | succ c =>
      have hsp1 : sumRange ((γ + (d + 1)) + c) g =
          sumRange (γ + (d + 1)) g + sumRange c (fun i => g (γ + (d + 1) + i)) :=
        sumRange_split g (γ + (d + 1)) c
      have hlen : γ + (d + 1) + c = d + s + 1 := by omega
      rw [hlen] at hsp1
      have hsp2 : sumRange (γ + (d + 1)) g =
          sumRange γ g + sumRange (d + 1) (fun i => g (γ + i)) :=
        sumRange_split g γ (d + 1)
      have hleft : sumRange γ g = 0 := by
        apply sumRange_zero_of
        intro a ha
        dsimp only [g]
        rw [if_neg (by omega)]
      have hright : sumRange c (fun i => g (γ + (d + 1) + i)) = 0 := by
        apply sumRange_zero_of
        intro i _
        dsimp only [g]
        rw [if_neg (by omega)]
      have hmid : sumRange (d + 1) (fun i => g (γ + i)) = sumRange (d + 1) f := by
        apply sumRange_congr
        intro i hi
        dsimp only [g]
        rw [if_pos (by omega)]
        have heq : γ + i - γ = i := by omega
        rw [heq]
      rw [hsp1, hsp2, hleft, hright, hmid]
      omega

private theorem urnStep_homog (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (hbal : isBalanced M s) (hP : isHomog d P) :
    isHomog (d + s) (urnStep M P) := by
  have ⟨hbal1, hbal2⟩ := hbal
  intro a b hab
  unfold urnStep
  have h1 : (if M.αp1 ≤ a + 1 ∧ M.β ≤ b then
      ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (b - M.β) else 0) = 0 := by
    split
    · rename_i hc
      rw [hP (a + 1 - M.αp1) (b - M.β) (by omega), Int.mul_zero]
    · rfl
  have h2 : (if M.γ ≤ a ∧ M.δp1 ≤ b + 1 then
      ((b + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (b + 1 - M.δp1) else 0) = 0 := by
    split
    · rename_i hc
      rw [hP (a - M.γ) (b + 1 - M.δp1) (by omega), Int.mul_zero]
    · rfl
  rw [h1, h2]
  omega

private theorem urnStep_totalMass (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (hbal : isBalanced M s) :
    totalMass (d + s) (urnStep M P) = (d : Int) * totalMass d P := by
  have ⟨hbal1, hbal2⟩ := hbal
  unfold totalMass urnStep
  rw [← sumRange_add]
  have hred :
      sumRange (d + s + 1) (fun a =>
        if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
          ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d + s - a - M.β)
        else 0) =
      sumRange (d + 1) (fun a' => (a' : Int) * P a' (d - a')) := by
    have hcongr :
        sumRange (d + s + 1) (fun a =>
          if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
            ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d + s - a - M.β)
          else 0) =
        sumRange (d + s + 1) (fun a =>
          if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
            ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d - (a + 1 - M.αp1))
          else 0) := by
      apply sumRange_congr
      intro a _
      split
      · rename_i hc
        have heq : d + s - a - M.β = d - (a + 1 - M.αp1) := by omega
        rw [heq]
      · rfl
    rw [hcongr]
    exact sumRange_red_shift d s M.αp1 M.β hbal.1
      (fun a' => (a' : Int) * P a' (d - a')) (by simp only [Int.ofNat_zero, Int.zero_mul])
  have hblue :
      sumRange (d + s + 1) (fun a =>
        if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
          ((d + s - a + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (d + s - a + 1 - M.δp1)
        else 0) =
      sumRange (d + 1) (fun a' => ((d - a' : Nat) : Int) * P a' (d - a')) := by
    have hcongr :
        sumRange (d + s + 1) (fun a =>
          if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
            ((d + s - a + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (d + s - a + 1 - M.δp1)
          else 0) =
        sumRange (d + s + 1) (fun a =>
          if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
            ((d - (a - M.γ) : Nat) : Int) * P (a - M.γ) (d - (a - M.γ))
          else 0) := by
      apply sumRange_congr
      intro a _
      split
      · rename_i hc
        have heq : d + s - a + 1 - M.δp1 = d - (a - M.γ) := by omega
        rw [heq]
      · rfl
    rw [hcongr]
    exact sumRange_blue_shift d s M.γ M.δp1 hbal.2
      (fun a' => ((d - a' : Nat) : Int) * P a' (d - a'))
      (by simp only [Nat.sub_self, Int.ofNat_zero, Int.zero_mul])
  rw [hred, hblue, sumRange_add, ← sumRange_scale]
  apply sumRange_congr
  intro a' ha'
  have hsum : (a' : Int) + ((d - a' : Nat) : Int) = (d : Int) := by omega
  rw [← Int.add_mul, hsum]

private theorem homog_and_mass (M : UrnMatrix) (s a0 b0 : Nat) (hbal : isBalanced M s) :
    ∀ n : Nat,
      isHomog (a0 + b0 + n * s) (urnHist M a0 b0 n) ∧
      totalMass (a0 + b0 + n * s) (urnHist M a0 b0 n) = risingStep (a0 + b0) s n
  | 0 => by
      simp only [Nat.zero_mul, Nat.add_zero, urnHist, risingStep]
      refine ⟨?_, ?_⟩
      · intro a b hab
        unfold initUrn
        rw [if_neg (by omega)]
      · unfold totalMass initUrn
        have hs := sumRange_single (fun a => if a = a0 ∧ a0 + b0 - a = b0 then (1 : Int) else 0)
          a0 (a0 + b0 + 1) (by omega)
          (fun i _ hne => by rw [if_neg (by omega)])
        rw [hs, if_pos (by omega)]
  | n + 1 => by
      have ⟨ihH, ihM⟩ := homog_and_mass M s a0 b0 hbal n
      have hdeg : a0 + b0 + (n + 1) * s = (a0 + b0 + n * s) + s := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hdeg]
      refine ⟨urnStep_homog M s (a0 + b0 + n * s) (urnHist M a0 b0 n) hbal ihH, ?_⟩
      change totalMass ((a0 + b0 + n * s) + s) (urnStep M (urnHist M a0 b0 n)) =
        ((a0 + b0 + n * s : Nat) : Int) * risingStep (a0 + b0) s n
      rw [urnStep_totalMass M s (a0 + b0 + n * s) (urnHist M a0 b0 n) hbal, ihM]

private theorem redMoment_step (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (hbal : isBalanced M s) (_hP : isHomog d P) :
    redMoment (d + s) (urnStep M P) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
        (M.γ : Int) * (d : Int) * totalMass d P := by
  have ⟨hbal1, hbal2⟩ := hbal
  unfold redMoment totalMass urnStep
  have hdist :
      sumRange (d + s + 1) (fun a => (a : Int) *
        ((if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
            ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d + s - a - M.β) else 0) +
         (if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
            ((d + s - a + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (d + s - a + 1 - M.δp1) else 0))) =
      sumRange (d + s + 1) (fun a =>
        if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
          (a : Int) * (((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d + s - a - M.β))
        else 0) +
      sumRange (d + s + 1) (fun a =>
        if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
          (a : Int) * (((d + s - a + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (d + s - a + 1 - M.δp1))
        else 0) := by
    rw [sumRange_add]
    apply sumRange_congr
    intro a _
    rw [Int.mul_add]
    congr 1
    · split <;> simp only [Int.mul_zero]
    · split <;> simp only [Int.mul_zero]
  rw [hdist]
  have hred :
      sumRange (d + s + 1) (fun a =>
        if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
          (a : Int) * (((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d + s - a - M.β))
        else 0) =
      sumRange (d + 1) (fun a' =>
        ((a' : Int) + ((M.αp1 : Int) - 1)) * ((a' : Int) * P a' (d - a'))) := by
    have hcongr :
        sumRange (d + s + 1) (fun a =>
          if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
            (a : Int) * (((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d + s - a - M.β))
          else 0) =
        sumRange (d + s + 1) (fun a =>
          if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
            (((a + 1 - M.αp1 : Nat) : Int) + ((M.αp1 : Int) - 1)) *
              (((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (d - (a + 1 - M.αp1)))
          else 0) := by
      apply sumRange_congr
      intro a _
      split
      · rename_i hc
        have ha : (a : Int) = ((a + 1 - M.αp1 : Nat) : Int) + ((M.αp1 : Int) - 1) := by omega
        have hb : d + s - a - M.β = d - (a + 1 - M.αp1) := by omega
        rw [ha, hb]
      · rfl
    rw [hcongr]
    exact sumRange_red_shift d s M.αp1 M.β hbal.1
      (fun a' => ((a' : Int) + ((M.αp1 : Int) - 1)) * ((a' : Int) * P a' (d - a')))
      (by simp only [Int.ofNat_zero, Int.zero_mul, Int.mul_zero])
  have hblue :
      sumRange (d + s + 1) (fun a =>
        if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
          (a : Int) * (((d + s - a + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (d + s - a + 1 - M.δp1))
        else 0) =
      sumRange (d + 1) (fun a' =>
        ((a' : Int) + (M.γ : Int)) * (((d - a' : Nat) : Int) * P a' (d - a'))) := by
    have hcongr :
        sumRange (d + s + 1) (fun a =>
          if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
            (a : Int) * (((d + s - a + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (d + s - a + 1 - M.δp1))
          else 0) =
        sumRange (d + s + 1) (fun a =>
          if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
            (((a - M.γ : Nat) : Int) + (M.γ : Int)) *
              (((d - (a - M.γ) : Nat) : Int) * P (a - M.γ) (d - (a - M.γ)))
          else 0) := by
      apply sumRange_congr
      intro a _
      split
      · rename_i hc
        have ha : (a : Int) = ((a - M.γ : Nat) : Int) + (M.γ : Int) := by omega
        have hb : d + s - a + 1 - M.δp1 = d - (a - M.γ) := by omega
        rw [ha, hb]
      · rfl
    rw [hcongr]
    exact sumRange_blue_shift d s M.γ M.δp1 hbal.2
      (fun a' => ((a' : Int) + (M.γ : Int)) * (((d - a' : Nat) : Int) * P a' (d - a')))
      (by simp only [Nat.sub_self, Int.ofNat_zero, Int.zero_mul, Int.mul_zero])
  rw [hred, hblue, sumRange_add, ← sumRange_scale, ← sumRange_scale, sumRange_add]
  apply sumRange_congr
  intro a' ha'
  have hda : ((d - a' : Nat) : Int) = (d : Int) - (a' : Int) := by omega
  rw [hda]
  have hpt :
      ((a' : Int) + ((M.αp1 : Int) - 1)) * (a' : Int) +
      ((a' : Int) + (M.γ : Int)) * ((d : Int) - (a' : Int)) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * (a' : Int) + (M.γ : Int) * (d : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul,
        Int.add_mul, Int.sub_mul]
    rw [Int.mul_comm (a' : Int) (d : Int), Int.mul_comm (M.γ : Int) (a' : Int)]
    omega
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, hpt]
  rw [Int.add_mul, Int.mul_assoc]

private theorem polya_zero_outside (a0 b0 : Nat) :
    ∀ (n a b : Nat), (a < a0 ∨ b < b0) → urnHist polyaUrn a0 b0 n a b = 0
  | 0, a, b, h => by
      unfold urnHist initUrn
      rw [if_neg (by omega)]
  | n + 1, a, b, h => by
      change (if 2 ≤ a + 1 ∧ 0 ≤ b then
        ((a + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a + 1 - 2) (b - 0) else 0) +
        (if 0 ≤ a ∧ 2 ≤ b + 1 then
        ((b + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a - 0) (b + 1 - 2) else 0) = 0
      have h1 : (if 2 ≤ a + 1 ∧ 0 ≤ b then
          ((a + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a + 1 - 2) (b - 0) else 0) = 0 := by
        split
        · rename_i hc
          rw [polya_zero_outside a0 b0 n (a + 1 - 2) (b - 0) (by omega), Int.mul_zero]
        · rfl
      have h2 : (if 0 ≤ a ∧ 2 ≤ b + 1 then
          ((b + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a - 0) (b + 1 - 2) else 0) = 0 := by
        split
        · rename_i hc
          rw [polya_zero_outside a0 b0 n (a - 0) (b + 1 - 2) (by omega), Int.mul_zero]
        · rfl
      rw [h1, h2]
      omega

private theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ _ => rfl
  | succ m ih =>
      cases k with
      | zero => omega
      | succ j =>
          unfold binom
          rw [ih j (by omega), ih (j + 1) (by omega)]
          omega

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      unfold binom
      rw [binom_self n, binom_gt n (n + 1) (by omega)]
      omega

private theorem risingStep_succ (t0 s n : Nat) :
    risingStep t0 s (n + 1) = ((t0 + n * s : Nat) : Int) * risingStep t0 s n := rfl

private theorem polya_closed_form (a0 b0 : Nat) :
    ∀ (n k : Nat), k ≤ n →
      urnHist polyaUrn a0 b0 n (a0 + k) (b0 + (n - k)) =
        binom n k * risingStep a0 1 k * risingStep b0 1 (n - k)
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      unfold urnHist initUrn binom risingStep
      rw [if_pos (by omega)]
      rfl
  | n + 1, k, hk => by
      change (if 2 ≤ a0 + k + 1 ∧ 0 ≤ b0 + (n + 1 - k) then
        ((a0 + k + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a0 + k + 1 - 2) (b0 + (n + 1 - k) - 0)
        else 0) +
        (if 0 ≤ a0 + k ∧ 2 ≤ b0 + (n + 1 - k) + 1 then
        ((b0 + (n + 1 - k) + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a0 + k - 0) (b0 + (n + 1 - k) + 1 - 2)
        else 0) =
        binom (n + 1) k * risingStep a0 1 k * risingStep b0 1 (n + 1 - k)
      cases k with
      | zero =>
          simp only [Nat.add_zero, Nat.sub_zero, binom, risingStep, Int.one_mul]
          have h1 : (if 2 ≤ a0 + 1 ∧ 0 ≤ b0 + (n + 1) then
              ((a0 + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a0 + 1 - 2) (b0 + (n + 1))
              else 0) = 0 := by
            split
            · rename_i hc
              rw [polya_zero_outside a0 b0 n (a0 + 1 - 2) (b0 + (n + 1)) (by omega), Int.mul_zero]
            · rfl
          have h2 : (if 0 ≤ a0 ∧ 2 ≤ b0 + (n + 1) + 1 then
              ((b0 + (n + 1) + 1 - 2 : Nat) : Int) *
                urnHist polyaUrn a0 b0 n a0 (b0 + (n + 1) + 1 - 2)
              else 0) =
              ((b0 + n * 1 : Nat) : Int) * risingStep b0 1 n := by
            rw [if_pos (by omega)]
            have ha : a0 = a0 + 0 := by omega
            have hb : b0 + (n + 1) + 1 - 2 = b0 + (n - 0) := by omega
            rw [hb]
            have hcf := polya_closed_form a0 b0 n 0 (by omega)
            simp only [Nat.add_zero, Nat.sub_zero, binom, risingStep, Int.one_mul] at hcf
            rw [Nat.sub_zero, hcf]
            simp only [Nat.mul_one]
          rw [h1, h2]
          omega
      | succ j =>
          by_cases hjn : j = n
          · subst hjn
            simp only [Nat.sub_self, binom_self, risingStep, Int.one_mul, Int.mul_one]
            have h1 : (if 2 ≤ a0 + (j + 1) + 1 ∧ 0 ≤ b0 + 0 then
                ((a0 + (j + 1) + 1 - 2 : Nat) : Int) *
                  urnHist polyaUrn a0 b0 j (a0 + (j + 1) + 1 - 2) (b0 + 0 - 0)
                else 0) =
                ((a0 + j * 1 : Nat) : Int) * risingStep a0 1 j := by
              rw [if_pos (by omega)]
              have ha : a0 + (j + 1) + 1 - 2 = a0 + j := by omega
              have hb : b0 + 0 - 0 = b0 + (j - j) := by omega
              rw [ha, hb, polya_closed_form a0 b0 j j (by omega)]
              simp only [Nat.mul_one]
              simp only [Nat.sub_self, binom_self, risingStep, Int.one_mul, Int.mul_one]
            have h2 : (if 0 ≤ a0 + (j + 1) ∧ 2 ≤ b0 + 0 + 1 then
                ((b0 + 0 + 1 - 2 : Nat) : Int) *
                  urnHist polyaUrn a0 b0 j (a0 + (j + 1) - 0) (b0 + 0 + 1 - 2)
                else 0) = 0 := by
              split
              · rename_i hc
                rw [polya_zero_outside a0 b0 j (a0 + (j + 1) - 0) (b0 + 0 + 1 - 2) (by omega),
                    Int.mul_zero]
              · rfl
            rw [h1, h2]
            omega
          · have hlt : j < n := by omega
            have h1 : (if 2 ≤ a0 + (j + 1) + 1 ∧ 0 ≤ b0 + (n + 1 - (j + 1)) then
                ((a0 + (j + 1) + 1 - 2 : Nat) : Int) *
                  urnHist polyaUrn a0 b0 n (a0 + (j + 1) + 1 - 2) (b0 + (n + 1 - (j + 1)) - 0)
                else 0) =
                binom n j * risingStep a0 1 (j + 1) * risingStep b0 1 (n + 1 - (j + 1)) := by
              rw [if_pos (by omega)]
              have ha : a0 + (j + 1) + 1 - 2 = a0 + j := by omega
              have hb : b0 + (n + 1 - (j + 1)) - 0 = b0 + (n - j) := by omega
              have hsub : n + 1 - (j + 1) = n - j := by omega
              rw [ha, hb, hsub, polya_closed_form a0 b0 n j (by omega), risingStep_succ]
              simp only [Nat.mul_one]
              rw [← Int.mul_assoc, ← Int.mul_assoc]
              congr 1
              rw [Int.mul_comm ((a0 + j : Nat) : Int) (binom n j), Int.mul_assoc]
            have h2 : (if 0 ≤ a0 + (j + 1) ∧ 2 ≤ b0 + (n + 1 - (j + 1)) + 1 then
                ((b0 + (n + 1 - (j + 1)) + 1 - 2 : Nat) : Int) *
                  urnHist polyaUrn a0 b0 n (a0 + (j + 1) - 0) (b0 + (n + 1 - (j + 1)) + 1 - 2)
                else 0) =
                binom n (j + 1) * risingStep a0 1 (j + 1) * risingStep b0 1 (n + 1 - (j + 1)) := by
              rw [if_pos (by omega)]
              have ha : a0 + (j + 1) - 0 = a0 + (j + 1) := by omega
              have hb : b0 + (n + 1 - (j + 1)) + 1 - 2 = b0 + (n - (j + 1)) := by omega
              have hsub : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
              rw [ha, hb, polya_closed_form a0 b0 n (j + 1) (by omega), hsub,
                  risingStep_succ b0 1 (n - (j + 1))]
              simp only [Nat.mul_one]
              rw [Int.mul_comm ((b0 + (n - (j + 1)) : Nat) : Int)]
              rw [Int.mul_assoc (binom n (j + 1) * risingStep a0 1 (j + 1))]
              rw [Int.mul_comm (risingStep b0 1 (n - (j + 1)))]
            rw [h1, h2]
            change binom n j * risingStep a0 1 (j + 1) * risingStep b0 1 (n + 1 - (j + 1)) +
              binom n (j + 1) * risingStep a0 1 (j + 1) * risingStep b0 1 (n + 1 - (j + 1)) =
              (binom n j + binom n (j + 1)) * risingStep a0 1 (j + 1) * risingStep b0 1 (n + 1 - (j + 1))
            rw [Int.add_mul, Int.add_mul]

private theorem binom_mul_fact :
    ∀ (n k : Nat), k ≤ n →
      binom n k * risingStep 1 1 k * risingStep 1 1 (n - k) = risingStep 1 1 n
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, k, hk => by
      cases k with
      | zero =>
          simp only [Nat.sub_zero, binom, risingStep, Int.one_mul]
      | succ j =>
          by_cases hjn : j = n
          · subst hjn
            simp only [Nat.sub_self, binom_self, risingStep, Int.one_mul, Int.mul_one]
          · have ih1 := binom_mul_fact n j (by omega)
            have ih2 := binom_mul_fact n (j + 1) (by omega)
            have hsub : n + 1 - (j + 1) = n - j := by omega
            rw [hsub]
            unfold binom
            rw [Int.add_mul, Int.add_mul]
            have hr1 : risingStep 1 1 (j + 1) = ((j + 1 : Nat) : Int) * risingStep 1 1 j := by
              rw [risingStep_succ]
              have h1j : 1 + j * 1 = j + 1 := by omega
              rw [h1j]
            have hr2 : risingStep 1 1 (n - j) =
                ((n - j : Nat) : Int) * risingStep 1 1 (n - (j + 1)) := by
              have hnj : n - j = (n - (j + 1)) + 1 := by omega
              have htmp : risingStep 1 1 ((n - (j + 1)) + 1) =
                  ((n - j : Nat) : Int) * risingStep 1 1 (n - (j + 1)) := by
                rw [risingStep_succ]
                have h1nj : 1 + (n - (j + 1)) * 1 = n - j := by omega
                rw [h1nj]
              rw [← hnj] at htmp
              exact htmp
            have ht1 : binom n j * risingStep 1 1 (j + 1) * risingStep 1 1 (n - j) =
                ((j + 1 : Nat) : Int) * risingStep 1 1 n := by
              rw [hr1, ← Int.mul_assoc, Int.mul_comm (binom n j) ((j + 1 : Nat) : Int),
                  Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (binom n j), ih1]
            have ht2 : binom n (j + 1) * risingStep 1 1 (j + 1) * risingStep 1 1 (n - j) =
                ((n - j : Nat) : Int) * risingStep 1 1 n := by
              rw [hr2, Int.mul_comm ((n - j : Nat) : Int), ← Int.mul_assoc, ih2, Int.mul_comm]
            rw [ht1, ht2, ← Int.add_mul, risingStep_succ]
            have hc : ((j + 1 : Nat) : Int) + ((n - j : Nat) : Int) = ((1 + n * 1 : Nat) : Int) := by
              omega
            rw [hc]

private theorem ehrenfest_thm (a0 b0 : Nat) :
    ∀ n : Nat,
      let d := a0 + b0
      let P := urnHist ehrenfestUrn a0 b0 n
      totalMass d P = (d : Int) ^ n ∧
      2 * redMoment d P - (d : Int) * totalMass d P =
        ((d : Int) - 2) ^ n * (2 * (a0 : Int) - (d : Int)) := by
  have hbal : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩
  intro n
  induction n with
  | zero =>
      dsimp only
      have hm : totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 0) = 1 := by
        have h := (homog_and_mass ehrenfestUrn 0 a0 b0 hbal 0).2
        simp only [Nat.zero_mul, Nat.add_zero, risingStep] at h
        exact h
      have hr : redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 0) = (a0 : Int) := by
        unfold redMoment urnHist initUrn
        have hs := sumRange_single
          (fun a => (a : Int) * if a = a0 ∧ a0 + b0 - a = b0 then (1 : Int) else 0)
          a0 (a0 + b0 + 1) (by omega)
          (fun i _ hne => by rw [if_neg (by omega), Int.mul_zero])
        rw [hs, if_pos (by omega), Int.mul_one]
      rw [hm, hr]
      refine ⟨rfl, ?_⟩
      simp only [Int.pow_zero, Int.one_mul, Int.mul_one]
  | succ m ih =>
      dsimp only at ih ⊢
      have hH : isHomog (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) := by
        have h := (homog_and_mass ehrenfestUrn 0 a0 b0 hbal m).1
        simp only [Nat.mul_zero, Nat.add_zero] at h
        exact h
      have hMstep : totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 (m + 1)) =
          ((a0 + b0 : Nat) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) := by
        have h := urnStep_totalMass ehrenfestUrn 0 (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) hbal
        simp only [Nat.add_zero] at h
        exact h
      have hRstep : redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 (m + 1)) =
          (((a0 + b0 : Nat) : Int) - 2) * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) +
          ((a0 + b0 : Nat) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) := by
        have h := redMoment_step ehrenfestUrn 0 (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) hbal hH
        simp only [Nat.add_zero] at h
        change redMoment (a0 + b0) (urnStep ehrenfestUrn (urnHist ehrenfestUrn a0 b0 m)) = _
        rw [h]
        have hα : (ehrenfestUrn.αp1 : Int) = 0 := rfl
        have hγ : (ehrenfestUrn.γ : Int) = 1 := rfl
        rw [hα, hγ]
        have hc1 : ((a0 + b0 : Nat) : Int) + (0 - 1) - 1 = ((a0 + b0 : Nat) : Int) - 2 := by omega
        have hc2 : 1 * ((a0 + b0 : Nat) : Int) = ((a0 + b0 : Nat) : Int) := by omega
        rw [hc1, hc2]
      refine ⟨?_, ?_⟩
      · rw [hMstep, ih.1, Int.pow_succ, Int.mul_comm]
      · rw [hMstep, hRstep]
        have hfact :
            2 * ((((a0 + b0 : Nat) : Int) - 2) * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) +
              ((a0 + b0 : Nat) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 m)) -
            ((a0 + b0 : Nat) : Int) *
              (((a0 + b0 : Nat) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 m)) =
            (((a0 + b0 : Nat) : Int) - 2) *
              (2 * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 m) -
               ((a0 + b0 : Nat) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 m)) := by
          rw [Int.mul_add, ← Int.mul_assoc 2, Int.mul_comm 2 (((a0 + b0 : Nat) : Int) - 2),
              Int.mul_assoc, Int.mul_sub, Int.sub_mul, Int.sub_mul]
          omega
        rw [hfact, ih.2, ← Int.mul_assoc, Int.pow_succ, Int.mul_comm (((a0 + b0 : Nat) : Int) - 2)]

private theorem friedman_witness :
    totalMass 4 (urnHist friedmanUrn 1 0 3) = 6 ∧
    urnHist friedmanUrn 1 0 3 1 3 = 1 ∧
    urnHist friedmanUrn 1 0 3 2 2 = 4 ∧
    urnHist friedmanUrn 1 0 3 3 1 = 1 ∧
    redMoment 4 (urnHist friedmanUrn 1 0 3) = 12 ∧
    totalMass 5 (urnHist friedmanUrn 1 0 4) = 24 ∧
    redMoment 5 (urnHist friedmanUrn 1 0 4) = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_163340

theorem OMA.solution : type_of% @OMA.S_mo_163340.main :=
  ⟨fun M s a0 b0 n hbal => OMA.P_mo_163340.homog_and_mass M s a0 b0 hbal n,
   OMA.P_mo_163340.redMoment_step,
   OMA.P_mo_163340.polya_closed_form,
   fun n k hk => by
     rw [OMA.P_mo_163340.polya_closed_form 1 1 n k hk]
     exact OMA.P_mo_163340.binom_mul_fact n k hk,
   OMA.P_mo_163340.ehrenfest_thm,
   OMA.P_mo_163340.friedman_witness⟩
