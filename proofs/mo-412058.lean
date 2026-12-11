import OMAStatements.S_mo_412058

open OMA.S_mo_412058

/-! ### Section 1: General Lie-Rinehart Koszul differential and right `D`-module compatibility -/

private lemma rmul_sub_right {D M : Type} [Ring D] [AddCommGroup M]
    (MM : RightDMod D M) (m : M) (P Q : D) :
    MM.rmul m (P - Q) = MM.rmul m P - MM.rmul m Q := by
  have h := MM.rmul_add_right m (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma eval0_sub_right {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] {A : DiffOpAlg R D Θ} {MM : RightDMod D M}
    (F : Balanced0 A MM (G := G)) (m : M) (P Q : D) :
    F.eval m (P - Q) = F.eval m P - F.eval m Q := by
  have h := F.add_right m (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma eval0_sub_left {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] {A : DiffOpAlg R D Θ} {MM : RightDMod D M}
    (F : Balanced0 A MM (G := G)) (m₁ m₂ : M) (P : D) :
    F.eval (m₁ - m₂) P = F.eval m₁ P - F.eval m₂ P := by
  have h := F.add_left (m₁ - m₂) m₂ P
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem part1_proof : Part1 := by
  intro R D Θ M G _ _ _ _ _ A MM F F1
  have hdefect : ∀ m f ξ P s,
      kosDiff1Sign A MM F s m ξ (A.ι f * P) - kosDiff1Sign A MM F s m (A.smulΘ f ξ) P =
        (1 + s) • F.eval m (A.ι (A.actR ξ f) * P) := by
    intro m f ξ P s
    unfold kosDiff1Sign
    have hswap : A.emb ξ * A.ι f = A.ι f * A.emb ξ + A.ι (A.actR ξ f) :=
      eq_add_of_sub_eq' (A.emb_comm_R ξ f)
    have h1 : F.eval (MM.rmul m (A.emb ξ)) (A.ι f * P) =
        F.eval (MM.rmul m (A.emb (A.smulΘ f ξ))) P + F.eval m (A.ι (A.actR ξ f) * P) := by
      rw [← F.balanced, ← MM.rmul_mul, hswap, MM.rmul_add_right, F.add_left, A.emb_smul,
          F.balanced]
    have h2 : F.eval m (A.emb ξ * (A.ι f * P)) =
        F.eval m (A.emb (A.smulΘ f ξ) * P) + F.eval m (A.ι (A.actR ξ f) * P) := by
      rw [← mul_assoc, hswap, add_mul, F.add_right, A.emb_smul]
    rw [h1, h2, zsmul_add, add_zsmul, one_zsmul]
    have hrearr : ∀ (a b c d : G), (a + c + (b + d)) - (a + b) = c + d := by
      intro a b c d
      rw [sub_eq_add_neg, neg_add_rev]
      calc
        a + c + (b + d) + (-b + -a) = (a + -a) + (b + -b) + (c + d) := by ac_rfl
        _ = c + d := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
    exact hrearr _ _ _ _
  refine ⟨hdefect, ?_, ?_, ?_, ?_⟩
  · intro m f ξ P
    constructor
    · unfold kosDiff1
      rw [A.emb_smul, ← MM.rmul_mul, mul_assoc, F.balanced]
    · have hd := hdefect m f ξ P (-1)
      have h0 : (1 + (-1 : Int)) • F.eval m (A.ι (A.actR ξ f) * P) = 0 := by
        have h10 : (1 + (-1 : Int)) = 0 := by omega
        rw [h10, zero_zsmul]
      rw [h0] at hd
      have heq := eq_of_sub_eq_zero hd
      have hsign : ∀ m' ξ' P', kosDiff1Sign A MM F (-1) m' ξ' P' = kosDiff1 A MM F m' ξ' P' := by
        intro m' ξ' P'
        unfold kosDiff1Sign kosDiff1
        rw [neg_one_zsmul, sub_eq_add_neg]
      rw [hsign, hsign] at heq
      exact heq.symm
  · intro m ξ P
    unfold kosAug0
    rw [← MM.rmul_mul, sub_self]
  · intro m ξ P
    unfold kosDiff2
    rw [A.bracket_self, F1.zero_ξ, sub_zero]
    have hcan : ∀ (a b : G), a - b - a + b = 0 := by
      intro a b
      rw [sub_eq_add_neg, sub_eq_add_neg]
      calc
        a + -b + -a + b = (a + -a) + (-b + b) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel, neg_add_cancel, add_zero]
    exact hcan _ _
  · intro m ξ₁ ξ₂ P
    unfold kosDiff1
    have hbr := A.emb_bracket ξ₁ ξ₂
    have hm : F.eval (MM.rmul m (A.emb (A.bracket ξ₁ ξ₂))) P =
        F.eval (MM.rmul (MM.rmul m (A.emb ξ₁)) (A.emb ξ₂)) P -
          F.eval (MM.rmul (MM.rmul m (A.emb ξ₂)) (A.emb ξ₁)) P := by
      rw [← hbr, rmul_sub_right, eval0_sub_left, MM.rmul_mul, MM.rmul_mul]
    have hP : F.eval m (A.emb (A.bracket ξ₁ ξ₂) * P) =
        F.eval m (A.emb ξ₁ * (A.emb ξ₂ * P)) - F.eval m (A.emb ξ₂ * (A.emb ξ₁ * P)) := by
      rw [← hbr, sub_mul, eval0_sub_right, mul_assoc, mul_assoc]
    rw [hm, hP]
    have hcan : ∀ (a b c d e f : G),
        (a - b) - (c - d) - (e - c) + (b - f) - ((a - e) - (f - d)) = 0 := by
      intro a b c d e f
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
      calc
        a + -b + (d + -c) + (c + -e) + (b + -f) + (f + -d + (e + -a))
            = (a + -a) + (-b + b) + (-c + c) + (d + -d) + (-e + e) + (-f + f) := by ac_rfl
        _ = 0 := by
          rw [add_neg_cancel, neg_add_cancel, neg_add_cancel, add_neg_cancel, neg_add_cancel,
              neg_add_cancel]
          simp only [add_zero]
    exact hcan _ _ _ _ _ _

private theorem part2_proof : Part2 := by
  intro R D Θ M G _ _ _ _ _ A MM F0 F1 actG hadd hsub hF0 hF1
  refine ⟨?_, ?_, ?_⟩
  · intro m P Q
    unfold kosAug0
    exact MM.rmul_mul m P Q
  · intro m ξ P Q
    unfold kosDiff1
    rw [hsub, hF0, hF0, mul_assoc]
  · intro m ξ₁ ξ₂ P Q
    unfold kosDiff2
    rw [hsub, hadd, hsub, hsub, hF1, hF1, hF1, hF1, hF1, mul_assoc, mul_assoc]

/-! ### Section 2: `sumFin`, `kosSign`, `popcount`, and all-degree Koszul complex (`Part3`) -/

private lemma sumFin_succ {G : Type} [AddCommGroup G] (n : Nat) (f : Fin (n + 1) → G) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := rfl

private lemma sumFin_congr {G : Type} [AddCommGroup G] :
    ∀ {n : Nat} {f g : Fin n → G}, (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    rw [sumFin_succ, sumFin_succ, h 0]
    congr 1
    exact sumFin_congr (fun i => h i.succ)

private lemma sumFin_zero {G : Type} [AddCommGroup G] :
    ∀ (n : Nat), sumFin n (fun _ => (0 : G)) = 0
  | 0 => rfl
  | n + 1 => by
    unfold sumFin
    rw [zero_add]
    exact sumFin_zero n

private lemma sumFin_add {G : Type} [AddCommGroup G] :
    ∀ (n : Nat) (f g : Fin n → G), sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => (add_zero 0).symm
  | n + 1, f, g => by
    unfold sumFin
    dsimp only
    rw [sumFin_add n]
    ac_rfl

private lemma sumFin_neg {G : Type} [AddCommGroup G] :
    ∀ (n : Nat) (f : Fin n → G), sumFin n (fun i => -f i) = -sumFin n f
  | 0, _ => neg_zero.symm
  | n + 1, f => by
    unfold sumFin
    dsimp only
    rw [sumFin_neg n, neg_add_rev, add_comm]

private lemma sumFin_map {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (L : G → H) (hadd : ∀ x y, L (x + y) = L x + L y) :
    ∀ (n : Nat) (f : Fin n → G), sumFin n (fun i => L (f i)) = L (sumFin n f)
  | 0, _ => by
    unfold sumFin
    have h0 : L 0 + L 0 = L 0 := by rw [← hadd, add_zero]
    have h0' : L 0 = 0 := by
      have := congrArg (· + -L 0) h0
      simp only [add_assoc, add_neg_cancel, add_zero] at this
      exact this
    exact h0'.symm
  | n + 1, f => by
    unfold sumFin
    dsimp only
    rw [hadd, sumFin_map L hadd n]

private lemma map_neg_of_add {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (L : G → H) (hadd : ∀ x y, L (x + y) = L x + L y) (x : G) :
    L (-x) = -L x := by
  have h0 : L 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have := congrArg (· + -L 0) h
    simp only [add_assoc, add_neg_cancel, add_zero] at this
    exact this.symm
  have h := hadd x (-x)
  rw [add_neg_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma map_sub_of_add {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (L : G → H) (hadd : ∀ x y, L (x + y) = L x + L y) (x y : G) :
    L (x - y) = L x - L y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hadd, map_neg_of_add L hadd]

private lemma map_kosSign_smul {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (L : G → H) (hadd : ∀ x y, L (x + y) = L x + L y)
    {n : Nat} (I : Fin n → Bool) (k : Fin n) (x : G) :
    L (kosSign I k • x) = kosSign I k • L x := by
  unfold kosSign
  split
  · rw [one_zsmul, one_zsmul]
  · rw [neg_one_zsmul, neg_one_zsmul, map_neg_of_add L hadd]

private lemma sumFin_antisymm {G : Type} [AddCommGroup G] :
    ∀ (n : Nat) (F : Fin n → Fin n → G),
      (∀ i, F i i = 0) → (∀ i j, F j i = -F i j) →
      sumFin n (fun i => sumFin n (fun j => F i j)) = 0
  | 0, _, _, _ => rfl
  | n + 1, F, hdiag, hanti => by
    rw [sumFin_succ]
    simp only [sumFin_succ]
    rw [hdiag 0, zero_add]
    rw [sumFin_add n]
    have hcol : sumFin n (fun i : Fin n => F i.succ 0) =
        -sumFin n (fun j : Fin n => F 0 j.succ) := by
      rw [← sumFin_neg]
      exact sumFin_congr (fun i => hanti 0 i.succ)
    have hrec : sumFin n (fun i : Fin n => sumFin n (fun j : Fin n => F i.succ j.succ)) = 0 :=
      sumFin_antisymm n (fun i j => F i.succ j.succ)
        (fun i => hdiag i.succ) (fun i j => hanti i.succ j.succ)
    rw [hcol, hrec, add_zero, add_neg_cancel]

private lemma countBefore_setBit_of_lt :
    ∀ {n : Nat} (I : Fin n → Bool) (j k : Fin n) (b : Bool),
      j.val < k.val → countBefore (setBit I k b) j = countBefore I j
  | 0, _, j, _, _, _ => Fin.elim0 j
  | _ + 1, _, ⟨0, _⟩, ⟨_, _⟩, _, _ => rfl
  | _ + 1, _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | n + 1, I, ⟨j + 1, hj⟩, ⟨k + 1, hk⟩, b, hlt => by
    unfold countBefore
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro h; exact Nat.zero_ne_add_one k (congrArg Fin.val h)
    have hset0 : setBit I ⟨k + 1, hk⟩ b ⟨0, Nat.zero_lt_succ n⟩ = I ⟨0, Nat.zero_lt_succ n⟩ := by
      unfold setBit; rw [if_neg h0]
    rw [hset0]
    congr 1
    have htail : (fun i : Fin n => setBit I ⟨k + 1, hk⟩ b i.succ) =
        setBit (fun i : Fin n => I i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ b := by
      funext i
      unfold setBit
      have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
        constructor
        · intro h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        · intro h; exact Fin.ext (by rw [Fin.val_succ, h])
      by_cases hi : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · rw [if_pos (hiff.mpr hi), if_pos hi]
      · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
    rw [htail]
    exact countBefore_setBit_of_lt (fun i => I i.succ)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ b (Nat.lt_of_succ_lt_succ hlt)

private lemma countBefore_setBit_true_of_gt :
    ∀ {n : Nat} (I : Fin n → Bool) (j k : Fin n),
      k.val < j.val → I k = false →
      countBefore (setBit I k true) j = countBefore I j + 1
  | 0, _, j, _, _, _ => Fin.elim0 j
  | _ + 1, _, ⟨0, _⟩, ⟨_, _⟩, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, I, ⟨j + 1, hj⟩, ⟨0, _⟩, _, hIk => by
    unfold countBefore
    have hset0 : setBit I ⟨0, Nat.zero_lt_succ n⟩ true ⟨0, Nat.zero_lt_succ n⟩ = true := by
      unfold setBit; rw [if_pos rfl]
    have htail : (fun i : Fin n => setBit I ⟨0, Nat.zero_lt_succ n⟩ true i.succ) =
        (fun i : Fin n => I i.succ) := by
      funext i; unfold setBit
      rw [if_neg (show i.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ from Fin.succ_ne_zero i)]
    rw [hset0, hIk, htail]
    simp only [ite_true, Bool.false_eq_true, ite_false, zero_add]
    omega
  | n + 1, I, ⟨j + 1, hj⟩, ⟨k + 1, hk⟩, hlt, hIk => by
    unfold countBefore
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro h; exact Nat.zero_ne_add_one k (congrArg Fin.val h)
    have hset0 : setBit I ⟨k + 1, hk⟩ true ⟨0, Nat.zero_lt_succ n⟩ = I ⟨0, Nat.zero_lt_succ n⟩ := by
      unfold setBit; rw [if_neg h0]
    rw [hset0]
    have htail : (fun i : Fin n => setBit I ⟨k + 1, hk⟩ true i.succ) =
        setBit (fun i : Fin n => I i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ true := by
      funext i; unfold setBit
      have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
        constructor
        · intro h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        · intro h; exact Fin.ext (by rw [Fin.val_succ, h])
      by_cases hi : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · rw [if_pos (hiff.mpr hi), if_pos hi]
      · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
    rw [htail]
    have hrec := countBefore_setBit_true_of_gt (fun i => I i.succ)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (Nat.lt_of_succ_lt_succ hlt) hIk
    rw [hrec]
    omega

private lemma kosSign_swap_ne {n : Nat} (I : Fin n → Bool) (j k : Fin n)
    (hne : j ≠ k) (hIj : I j = false) (hIk : I k = false) :
    kosSign I k * kosSign (setBit I k true) j = -(kosSign I j * kosSign (setBit I j true) k) := by
  have hne_val : j.val ≠ k.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · have h1 := countBefore_setBit_of_lt I j k true hlt
    have h2 := countBefore_setBit_true_of_gt I k j hlt hIj
    unfold kosSign
    rw [h1, h2]
    have hmod : (countBefore I k + 1) % 2 = 0 ↔ countBefore I k % 2 ≠ 0 := by omega
    by_cases hk : countBefore I k % 2 = 0 <;> by_cases hj : countBefore I j % 2 = 0 <;>
      simp [hk, hj, hmod]
  · have h1 := countBefore_setBit_of_lt I k j true hgt
    have h2 := countBefore_setBit_true_of_gt I j k hgt hIk
    unfold kosSign
    rw [h1, h2]
    have hmod : (countBefore I j + 1) % 2 = 0 ↔ countBefore I j % 2 ≠ 0 := by omega
    by_cases hk : countBefore I k % 2 = 0 <;> by_cases hj : countBefore I j % 2 = 0 <;>
      simp [hk, hj, hmod]

private lemma setBit_comm {n : Nat} (I : Fin n → Bool) (j k : Fin n) (b₁ b₂ : Bool)
    (hne : j ≠ k) :
    setBit (setBit I j b₁) k b₂ = setBit (setBit I k b₂) j b₁ := by
  funext i
  unfold setBit
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
  · by_cases hij : i = j
    · subst hij; rw [if_neg hik, if_pos rfl, if_pos rfl]
    · rw [if_neg hik, if_neg hij, if_neg hij, if_neg hik]

private lemma decCoord_comm {n : Nat} (α : Fin n → Nat) (j k : Fin n) (hne : j ≠ k) :
    decCoord (decCoord α j) k = decCoord (decCoord α k) j := by
  funext i
  unfold decCoord
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl, if_neg hne.symm, if_pos rfl, if_neg hne.symm]
  · by_cases hij : i = j
    · subst hij; rw [if_neg hik, if_pos rfl, if_pos rfl, if_neg hik]
    · rw [if_neg hik, if_neg hij, if_neg hij, if_neg hik]

private lemma decCoord_ne {n : Nat} (α : Fin n → Nat) (j k : Fin n) (hne : j ≠ k) :
    decCoord α j k = α k := by
  unfold decCoord; rw [if_neg hne.symm]

private lemma kosDiffAll_sq {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod n M) (c : KosChain n M) (I : Fin n → Bool) (α : Fin n → Nat) :
    kosDiffAll CM (kosDiffAll CM c) I α = 0 := by
  unfold kosDiffAll
  let term : Fin n → Fin n → M := fun k j =>
    if I k then 0
    else if setBit I k true j then 0
    else
      (kosSign I k * kosSign (setBit I k true) j) •
        ((CM.act (CM.act (c (setBit (setBit I k true) j true) α) j) k -
          (if α j = 0 then 0 else CM.act (c (setBit (setBit I k true) j true) (decCoord α j)) k)) -
         (if α k = 0 then 0
          else
            CM.act (c (setBit (setBit I k true) j true) (decCoord α k)) j -
              (if decCoord α k j = 0 then 0
               else c (setBit (setBit I k true) j true) (decCoord (decCoord α k) j))))
  have heq :
      sumFin n (fun k =>
        if I k then 0
        else
          kosSign I k •
            (CM.act
              (sumFin n (fun j =>
                if setBit I k true j then 0
                else
                  kosSign (setBit I k true) j •
                    (CM.act (c (setBit (setBit I k true) j true) α) j -
                      if α j = 0 then 0 else c (setBit (setBit I k true) j true) (decCoord α j))))
              k -
              if α k = 0 then 0
              else
                sumFin n (fun j =>
                  if setBit I k true j then 0
                  else
                    kosSign (setBit I k true) j •
                      (CM.act (c (setBit (setBit I k true) j true) (decCoord α k)) j -
                        if decCoord α k j = 0 then 0
                        else c (setBit (setBit I k true) j true) (decCoord (decCoord α k) j))))) =
      sumFin n (fun k => sumFin n (fun j => term k j)) := by
    apply sumFin_congr
    intro k
    by_cases hIk : I k = true
    · simp only [term, hIk, ite_true]
      exact (sumFin_zero n).symm
    · have hIk_f : I k = false := Bool.eq_false_iff.mpr hIk
      simp only [term, hIk_f, Bool.false_eq_true, ite_false]
      rw [← sumFin_map (fun x => CM.act x k) (fun x y => CM.act_add x y k)]
      have hsub_sum : ∀ (f g : Fin n → M),
          sumFin n f - (if α k = 0 then 0 else sumFin n g) =
            sumFin n (fun j => f j - if α k = 0 then 0 else g j) := by
        intro f g
        by_cases hαk : α k = 0
        · simp only [hαk, ite_true, sub_zero]
        · simp only [hαk, ite_false]
          rw [sub_eq_add_neg, ← sumFin_neg, ← sumFin_add]
          exact sumFin_congr (fun j => (sub_eq_add_neg _ _).symm)
      rw [hsub_sum]
      rw [← sumFin_map (fun x => kosSign I k • x) (fun x y => zsmul_add x y _)]
      apply sumFin_congr
      intro j
      by_cases hIjk : setBit I k true j = true
      · simp only [hIjk, ite_true, CM.act_zero, sub_self, zsmul_zero, ite_self]
      · have hIjk_f : setBit I k true j = false := Bool.eq_false_iff.mpr hIjk
        simp only [hIjk_f, Bool.false_eq_true, ite_false]
        rw [map_kosSign_smul (fun x => CM.act x k) (fun x y => CM.act_add x y k)]
        rw [map_sub_of_add (fun x => CM.act x k) (fun x y => CM.act_add x y k)]
        have hif_act : CM.act (if α j = 0 then 0 else c (setBit (setBit I k true) j true) (decCoord α j)) k =
            if α j = 0 then 0 else CM.act (c (setBit (setBit I k true) j true) (decCoord α j)) k := by
          split <;> simp [CM.act_zero]
        rw [hif_act]
        have hif_smul : (if α k = 0 then 0
            else kosSign (setBit I k true) j •
              (CM.act (c (setBit (setBit I k true) j true) (decCoord α k)) j -
                if decCoord α k j = 0 then 0
                else c (setBit (setBit I k true) j true) (decCoord (decCoord α k) j))) =
            kosSign (setBit I k true) j •
              (if α k = 0 then 0
               else CM.act (c (setBit (setBit I k true) j true) (decCoord α k)) j -
                 if decCoord α k j = 0 then 0
                 else c (setBit (setBit I k true) j true) (decCoord (decCoord α k) j)) := by
          by_cases hαk : α k = 0
          · rw [if_pos hαk, if_pos hαk, zsmul_zero]
          · rw [if_neg hαk, if_neg hαk]
        rw [hif_smul, ← zsmul_sub, ← mul_zsmul]
  rw [heq]
  apply sumFin_antisymm n term
  · intro i
    simp only [term]
    by_cases hIi : I i = true
    · simp [hIi]
    · have hset : setBit I i true i = true := by unfold setBit; rw [if_pos rfl]
      simp [hIi, hset]
  · intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : term i i = 0 := by
        simp only [term]
        by_cases hIi : I i = true
        · simp [hIi]
        · have hset : setBit I i true i = true := by unfold setBit; rw [if_pos rfl]
          simp [hIi, hset]
      rw [h0, neg_zero]
    · simp only [term]
      by_cases hIi : I i = true
      · have hsetj : setBit I j true i = true := by unfold setBit; rw [if_neg hij, hIi]
        by_cases hIj : I j = true <;> simp [hIi, hIj, hsetj]
      · by_cases hIj : I j = true
        · have hseti : setBit I i true j = true := by unfold setBit; rw [if_neg (Ne.symm hij), hIj]
          simp [hIi, hIj, hseti]
        · have hIi_f : I i = false := Bool.eq_false_iff.mpr hIi
          have hIj_f : I j = false := Bool.eq_false_iff.mpr hIj
          have hseti : setBit I i true j = false := by unfold setBit; rw [if_neg (Ne.symm hij), hIj_f]
          have hsetj : setBit I j true i = false := by unfold setBit; rw [if_neg hij, hIi_f]
          simp only [hIi_f, hIj_f, hseti, hsetj, Bool.false_eq_true, ite_false]
          rw [kosSign_swap_ne I i j hij hIi_f hIj_f, neg_zsmul]
          congr 1
          rw [setBit_comm I j i true true (Ne.symm hij)]
          rw [CM.act_comm _ i j]
          rw [decCoord_ne α j i (Ne.symm hij), decCoord_ne α i j hij]
          rw [decCoord_comm α j i (Ne.symm hij)]
          by_cases hαi : α i = 0 <;> by_cases hαj : α j = 0
          · simp only [hαi, hαj, ite_true, sub_zero]
          · simp only [hαi, hαj, ite_true, ite_false, sub_zero]
          · simp only [hαi, hαj, ite_true, ite_false, sub_zero]
          · congr 1
            simp only [hαi, hαj, ite_false]
            have h4 : ∀ (a b c d : M), (a - b) - (c - d) = (a - c) - (b - d) := by
              intro a b c d
              simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
              rw [add_assoc, add_assoc, add_left_comm (-b) d, add_left_comm (-c) d,
                  add_comm (-b) (-c)]
            exact h4 _ _ _ _

private lemma popcount_setBit_true :
    ∀ {n : Nat} (I : Fin n → Bool) (k : Fin n),
      I k = false → popcount (setBit I k true) = popcount I + 1
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, I, ⟨0, _⟩, hIk => by
    unfold popcount
    have hset0 : setBit I ⟨0, Nat.zero_lt_succ n⟩ true ⟨0, Nat.zero_lt_succ n⟩ = true := by
      unfold setBit; rw [if_pos rfl]
    have htail : (fun i : Fin n => setBit I ⟨0, Nat.zero_lt_succ n⟩ true i.succ) =
        (fun i : Fin n => I i.succ) := by
      funext i; unfold setBit
      rw [if_neg (show i.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ from Fin.succ_ne_zero i)]
    rw [hset0, hIk, htail]
    simp only [ite_true, Bool.false_eq_true, ite_false, zero_add]
    omega
  | n + 1, I, ⟨k + 1, hk⟩, hIk => by
    unfold popcount
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro h; exact Nat.zero_ne_add_one k (congrArg Fin.val h)
    have hset0 : setBit I ⟨k + 1, hk⟩ true ⟨0, Nat.zero_lt_succ n⟩ = I ⟨0, Nat.zero_lt_succ n⟩ := by
      unfold setBit; rw [if_neg h0]
    rw [hset0]
    have htail : (fun i : Fin n => setBit I ⟨k + 1, hk⟩ true i.succ) =
        setBit (fun i : Fin n => I i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ true := by
      funext i; unfold setBit
      have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
        constructor
        · intro h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        · intro h; exact Fin.ext (by rw [Fin.val_succ, h])
      by_cases hi : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · rw [if_pos (hiff.mpr hi), if_pos hi]
      · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
    rw [htail]
    rw [popcount_setBit_true (fun i => I i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hIk]
    omega

private lemma kosDiffAll_inDegree {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod n M) (c : KosChain n M) (p : Nat)
    (hdeg : InDegree c (p + 1)) : InDegree (kosDiffAll CM c) p := by
  intro I α hne
  unfold kosDiffAll
  refine (sumFin_congr ?_).trans (sumFin_zero n)
  intro k
  by_cases hIk : I k = true
  · rw [if_pos hIk]
  · have hIk_f : I k = false := Bool.eq_false_iff.mpr hIk
    have hpop : popcount (setBit I k true) ≠ p + 1 := by
      rw [popcount_setBit_true I k hIk_f]; omega
    rw [if_neg hIk, hdeg (setBit I k true) α hpop, CM.act_zero]
    have h2 : (if α k = 0 then (0 : M) else c (setBit I k true) (decCoord α k)) = 0 := by
      split
      · rfl
      · exact hdeg (setBit I k true) (decCoord α k) hpop
    rw [h2, sub_zero, zsmul_zero]

private lemma kosDiffAll_kosRmulDeriv {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod n M) (c : KosChain n M) (r : Fin n)
    (I : Fin n → Bool) (α : Fin n → Nat) :
    kosDiffAll CM (kosRmulDeriv c r) I α = kosRmulDeriv (kosDiffAll CM c) r I α := by
  unfold kosDiffAll kosRmulDeriv
  by_cases hαr : α r = 0
  · rw [if_pos hαr]
    refine (sumFin_congr ?_).trans (sumFin_zero n)
    intro k
    by_cases hIk : I k = true
    · rw [if_pos hIk]
    · rw [if_neg hIk, if_pos hαr, CM.act_zero]
      by_cases hkr : k = r
      · subst hkr; rw [if_pos hαr, sub_zero, zsmul_zero]
      · have h2 : (if α k = 0 then (0 : M) else if decCoord α k r = 0 then 0 else c (setBit I k true) (decCoord (decCoord α k) r)) = 0 := by
          split
          · rfl
          · rw [decCoord_ne α k r hkr, if_pos hαr]
        rw [h2, sub_zero, zsmul_zero]
  · rw [if_neg hαr]
    apply sumFin_congr
    intro k
    by_cases hIk : I k = true
    · rw [if_pos hIk, if_pos hIk]
    · rw [if_neg hIk, if_neg hIk, if_neg hαr]
      congr 1
      by_cases hkr : k = r
      · subst hkr
        rw [if_neg hαr]
      · rw [decCoord_ne α k r hkr, decCoord_ne α r k (Ne.symm hkr), decCoord_comm α k r hkr]
        congr 1
        by_cases hαk : α k = 0
        · rw [if_pos hαk, if_pos hαk]
        · rw [if_neg hαk, if_neg hαk, if_neg hαr]

private lemma kosDiffAll_map {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod n M) (c : KosChain n M) (L : M → M)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hcomm : ∀ x k, L (CM.act x k) = CM.act (L x) k)
    (I : Fin n → Bool) (α : Fin n → Nat) :
    kosDiffAll CM (fun I' α' => L (c I' α')) I α = L (kosDiffAll CM c I α) := by
  unfold kosDiffAll
  rw [← sumFin_map L hadd n]
  apply sumFin_congr
  intro k
  have hL0 : L 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have := congrArg (· + -L 0) h
    simp only [add_assoc, add_neg_cancel, add_zero] at this
    exact this.symm
  by_cases hIk : I k = true
  · rw [if_pos hIk, if_pos hIk, hL0]
  · rw [if_neg hIk, if_neg hIk, map_kosSign_smul L hadd, map_sub_of_add L hadd, hcomm]
    congr 2
    by_cases hαk : α k = 0
    · rw [if_pos hαk, if_pos hαk, hL0]
    · rw [if_neg hαk, if_neg hαk]

private lemma popcount_deRhamDual :
    ∀ {n : Nat} (I : Fin n → Bool), popcount (deRhamDual I) + popcount I = n
  | 0, _ => rfl
  | n + 1, I => by
    unfold popcount deRhamDual
    have hrec := popcount_deRhamDual (fun i : Fin n => I i.succ)
    unfold deRhamDual at hrec
    cases h0 : I ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, zero_add]
      have : (1 + popcount (fun i : Fin n => !(I i.succ))) + popcount (fun i : Fin n => I i.succ) =
          1 + (popcount (fun i : Fin n => !(I i.succ)) + popcount (fun i : Fin n => I i.succ)) := by omega
      rw [this, hrec]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, zero_add]
      have : popcount (fun i : Fin n => !(I i.succ)) + (1 + popcount (fun i : Fin n => I i.succ)) =
          1 + (popcount (fun i : Fin n => !(I i.succ)) + popcount (fun i : Fin n => I i.succ)) := by omega
      rw [this, hrec]; omega

private theorem part3_proof : Part3 := by
  intro n M _ CM c
  refine ⟨kosDiffAll_sq CM c, kosDiffAll_inDegree CM c, kosDiffAll_kosRmulDeriv CM c,
    kosDiffAll_map CM c, ?_, ?_⟩
  · intro I
    constructor
    · funext k; unfold deRhamDual; cases I k <;> rfl
    · exact popcount_deRhamDual I
  · intro J α
    unfold twistedDRDiff kosDiffAll
    apply sumFin_congr
    intro k
    have hdual : deRhamDual (setBit J k false) = setBit (deRhamDual J) k true := by
      funext i; unfold deRhamDual setBit
      by_cases hik : i = k <;> simp [hik]
    cases hJk : J k
    · simp [deRhamDual, hJk]
    · simp [deRhamDual, hJk, hdual]

/-! ### Section 3: Inductive contracting homotopy and exactness (`Part4`) -/

private def iterAct {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) : Nat → M → M
  | 0, m => m
  | r + 1, m => CM.act (iterAct CM k r m) k

private lemma iterAct_zero {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) : ∀ r, iterAct CM k r 0 = 0
  | 0 => rfl
  | r + 1 => by unfold iterAct; rw [iterAct_zero CM k r, CM.act_zero]

private lemma iterAct_add {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) : ∀ r x y, iterAct CM k r (x + y) = iterAct CM k r x + iterAct CM k r y
  | 0, _, _ => rfl
  | r + 1, x, y => by unfold iterAct; rw [iterAct_add CM k r, CM.act_add]

private lemma iterAct_comm_act {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k j : Fin n) : ∀ r x, iterAct CM k r (CM.act x j) = CM.act (iterAct CM k r x) j
  | 0, _ => rfl
  | r + 1, x => by unfold iterAct; rw [iterAct_comm_act CM k j r, CM.act_comm]

private def sumNat {G : Type} [AddCommGroup G] : Nat → (Nat → G) → G
  | 0, _ => 0
  | m + 1, f => sumNat m f + f m

private lemma sumNat_congr {G : Type} [AddCommGroup G] :
    ∀ {m : Nat} {f g : Nat → G}, (∀ j, j < m → f j = g j) → sumNat m f = sumNat m g
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    unfold sumNat
    rw [sumNat_congr (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private lemma sumNat_zero {G : Type} [AddCommGroup G] :
    ∀ (m : Nat), sumNat m (fun _ => (0 : G)) = 0
  | 0 => rfl
  | m + 1 => by unfold sumNat; rw [sumNat_zero m, add_zero]

private lemma sumNat_add {G : Type} [AddCommGroup G] :
    ∀ (m : Nat) (f g : Nat → G), sumNat m (fun r => f r + g r) = sumNat m f + sumNat m g
  | 0, _, _ => (add_zero 0).symm
  | m + 1, f, g => by
    unfold sumNat; dsimp only; rw [sumNat_add m]; ac_rfl

private lemma sumNat_map {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (L : G → H) (hadd : ∀ x y, L (x + y) = L x + L y) :
    ∀ (m : Nat) (f : Nat → G), sumNat m (fun j => L (f j)) = L (sumNat m f)
  | 0, _ => by
    unfold sumNat
    have h0 : L 0 + L 0 = L 0 := by rw [← hadd, add_zero]
    have h0' : L 0 = 0 := by
      have := congrArg (· + -L 0) h0
      simp only [add_assoc, add_neg_cancel, add_zero] at this
      exact this
    exact h0'.symm
  | m + 1, f => by
    unfold sumNat; dsimp only; rw [hadd, sumNat_map L hadd m]

private lemma sumNat_swap_fin {G : Type} [AddCommGroup G] :
    ∀ {n : Nat} (m : Nat) (F : Nat → Fin n → G),
      sumNat m (fun r => sumFin n (fun k => F r k)) =
        sumFin n (fun k => sumNat m (fun r => F r k))
  | n, 0, _ => (sumFin_zero n).symm
  | _, m + 1, F => by
    unfold sumNat; dsimp only; rw [sumNat_swap_fin m, ← sumFin_add]

private lemma sumNat_telescope {G : Type} [AddCommGroup G] :
    ∀ (m : Nat) (f : Nat → G), sumNat m (fun j => f j - f (j + 1)) = f 0 - f m
  | 0, f => (sub_self (f 0)).symm
  | m + 1, f => by
    unfold sumNat; dsimp only
    rw [sumNat_telescope m f, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc
      f 0 + -f m + (f m + -f (m + 1)) = f 0 + (-f m + f m) + -f (m + 1) := by ac_rfl
      _ = f 0 + -f (m + 1) := by rw [neg_add_cancel, add_zero]

private def consBool {n : Nat} (b : Bool) (I' : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b I'

private def consNat {n : Nat} (a : Nat) (α' : Fin n → Nat) : Fin (n + 1) → Nat :=
  Fin.cases a α'

private def tailBool {n : Nat} (I : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => I i.succ

private def tailNat {n : Nat} (α : Fin (n + 1) → Nat) : Fin n → Nat :=
  fun i => α i.succ

private def addCoord0 {n : Nat} (α : Fin (n + 1) → Nat) (d : Nat) : Fin (n + 1) → Nat :=
  consNat (α 0 + d) (tailNat α)

private def restrictCM {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) : CommDerivMod n M where
  act m i := CM.act m i.succ
  act_add m₁ m₂ i := CM.act_add m₁ m₂ i.succ
  act_zero i := CM.act_zero i.succ
  act_comm m i j := CM.act_comm m i.succ j.succ

private lemma consBool_tail {n : Nat} (I : Fin (n + 1) → Bool) :
    consBool (I 0) (tailBool I) = I := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

private lemma consNat_tail {n : Nat} (α : Fin (n + 1) → Nat) :
    consNat (α 0) (tailNat α) = α := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

private lemma setBit_zero_eq {n : Nat} (I : Fin (n + 1) → Bool) (b : Bool) :
    setBit I 0 b = consBool b (tailBool I) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold setBit consBool; rw [if_pos rfl]; rfl
  · intro j; unfold setBit consBool tailBool; rw [if_neg (Fin.succ_ne_zero j)]; rfl

private lemma decCoord_zero_eq {n : Nat} (α : Fin (n + 1) → Nat) :
    decCoord α 0 = consNat (α 0 - 1) (tailNat α) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold decCoord consNat; rw [if_pos rfl]; rfl
  · intro j; unfold decCoord consNat tailNat; rw [if_neg (Fin.succ_ne_zero j)]; rfl

private lemma setBit_succ_consBool {n : Nat} (b : Bool) (I' : Fin n → Bool) (k : Fin n) (b' : Bool) :
    setBit (consBool b I') k.succ b' = consBool b (setBit I' k b') := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold setBit consBool; rw [if_neg (Ne.symm (Fin.succ_ne_zero k))]; rfl
  · intro j; unfold setBit consBool
    have hiff : j.succ = k.succ ↔ j = k := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
    by_cases hjk : j = k
    · rw [if_pos (hiff.mpr hjk)]; simp [hjk]
    · rw [if_neg (fun h => hjk (hiff.mp h))]; simp [hjk]

private lemma decCoord_succ_consNat {n : Nat} (a : Nat) (α' : Fin n → Nat) (k : Fin n) :
    decCoord (consNat a α') k.succ = consNat a (decCoord α' k) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold decCoord consNat; rw [if_neg (Ne.symm (Fin.succ_ne_zero k))]; rfl
  · intro j; unfold decCoord consNat
    have hiff : j.succ = k.succ ↔ j = k := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
    by_cases hjk : j = k
    · rw [if_pos (hiff.mpr hjk)]; simp [hjk]
    · rw [if_neg (fun h => hjk (hiff.mp h))]; simp [hjk]

private lemma countBefore_consBool_succ {n : Nat} (b : Bool) (I' : Fin n → Bool) (k : Fin n) :
    countBefore (consBool b I') k.succ = (if b then 1 else 0) + countBefore I' k := by
  cases k with
  | mk j hj => rfl

private lemma kosSign_consBool_succ {n : Nat} (b : Bool) (I' : Fin n → Bool) (k : Fin n) :
    kosSign (consBool b I') k.succ = (if b then -1 else 1) * kosSign I' k := by
  unfold kosSign
  rw [countBefore_consBool_succ]
  cases b
  · simp
  · simp only [ite_true]
    have hmod : (1 + countBefore I' k) % 2 = 0 ↔ countBefore I' k % 2 ≠ 0 := by omega
    by_cases h : countBefore I' k % 2 = 0 <;> simp [h, hmod]

private def εStep {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (B : Nat) (c : KosChain (n + 1) M) : KosChain n M :=
  fun I' α' =>
    sumNat (B + 1) (fun r => iterAct CM 0 r (c (consBool false I') (consNat r α')))

private def sStep {n : Nat} {M : Type} [AddCommGroup M]
    (c' : KosChain n M) : KosChain (n + 1) M :=
  fun I α => if I 0 = false ∧ α 0 = 0 then c' (tailBool I) (tailNat α) else 0

private def hStep {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (B : Nat) (c : KosChain (n + 1) M) : KosChain (n + 1) M :=
  fun I α =>
    if I 0 = true then
      -sumNat B (fun j => iterAct CM 0 j (c (setBit I 0 false) (addCoord0 α (j + 1))))
    else 0

private lemma εStep_hasBound {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (B : Nat) (c : KosChain (n + 1) M)
    (hB : HasBound c B) : HasBound (εStep CM B c) B := by
  rintro I' α' ⟨k, hk⟩
  unfold εStep
  refine (sumNat_congr ?_).trans (sumNat_zero (B + 1))
  intro r _
  have hc : c (consBool false I') (consNat r α') = 0 := hB _ _ ⟨k.succ, hk⟩
  rw [hc, iterAct_zero]

private lemma εStep_sStep {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (B : Nat) (c' : KosChain n M)
    (I' : Fin n → Bool) (α' : Fin n → Nat) :
    εStep CM B (sStep c') I' α' = c' I' α' := by
  unfold εStep
  have hsum : ∀ m, sumNat (m + 1)
      (fun r => iterAct CM 0 r (sStep c' (consBool false I') (consNat r α'))) =
      c' I' α' := by
    intro m
    induction m with
    | zero =>
      simp only [sumNat, sStep, iterAct, zero_add]
      have h0 : consBool false I' 0 = false := rfl
      have ha : consNat 0 α' 0 = 0 := rfl
      rw [if_pos ⟨h0, ha⟩]
      rfl
    | succ m ih =>
      unfold sumNat; dsimp only; rw [ih]
      have hz : sStep c' (consBool false I') (consNat (m + 1) α') = 0 := by
        unfold sStep
        have hne : consNat (m + 1) α' 0 ≠ 0 := Nat.succ_ne_zero m
        rw [if_neg (fun h => hne h.2)]
      rw [hz, iterAct_zero, add_zero]
  exact hsum B

private lemma εStep_chainMap {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (B : Nat) (c : KosChain (n + 1) M)
    (hB : HasBound c B) (I' : Fin n → Bool) (α' : Fin n → Nat) :
    εStep CM B (kosDiffAll CM c) I' α' = kosDiffAll (restrictCM CM) (εStep CM B c) I' α' := by
  have hsplit : ∀ r, kosDiffAll CM c (consBool false I') (consNat r α') =
      (CM.act (c (consBool true I') (consNat r α')) 0 -
        (if r = 0 then 0 else c (consBool true I') (consNat (r - 1) α'))) +
      sumFin n (fun k =>
        if I' k then 0
        else
          kosSign I' k •
            (CM.act (c (consBool false (setBit I' k true)) (consNat r α')) k.succ -
              if α' k = 0 then 0
              else c (consBool false (setBit I' k true)) (consNat r (decCoord α' k)))) := by
    intro r
    unfold kosDiffAll
    rw [sumFin_succ]
    have h0I : consBool false I' 0 = false := rfl
    have h0sign : kosSign (consBool false I') 0 = 1 := rfl
    have hset0 : setBit (consBool false I') 0 true = consBool true I' := by
      rw [setBit_zero_eq]; rfl
    have hdec0 : decCoord (consNat r α') 0 = consNat (r - 1) α' := by
      rw [decCoord_zero_eq]; rfl
    have h0α : consNat r α' 0 = r := rfl
    rw [h0I, h0sign, hset0, hdec0, h0α]
    simp only [Bool.false_eq_true, ite_false, one_zsmul]
    congr 1
    apply sumFin_congr
    intro k
    have hIk : consBool false I' k.succ = I' k := rfl
    have hαk : consNat r α' k.succ = α' k := rfl
    rw [hIk, hαk, kosSign_consBool_succ, setBit_succ_consBool, decCoord_succ_consNat]
    simp
  have hzero_part : sumNat (B + 1) (fun r =>
      iterAct CM 0 r
        (CM.act (c (consBool true I') (consNat r α')) 0 -
          if r = 0 then 0 else c (consBool true I') (consNat (r - 1) α'))) = 0 := by
    let g : Nat → M := fun r =>
      if r = 0 then 0 else iterAct CM 0 r (c (consBool true I') (consNat (r - 1) α'))
    have htel := sumNat_telescope (B + 1) g
    have hneg : sumNat (B + 1) (fun r =>
        iterAct CM 0 r
          (CM.act (c (consBool true I') (consNat r α')) 0 -
            if r = 0 then 0 else c (consBool true I') (consNat (r - 1) α'))) =
        -sumNat (B + 1) (fun r => g r - g (r + 1)) := by
      rw [← sumNat_map (fun x => -x) (fun x y => by rw [neg_add_rev, add_comm])]
      apply sumNat_congr
      intro r _
      rw [map_sub_of_add _ (iterAct_add CM _ r)]
      have hact : iterAct CM 0 r (CM.act (c (consBool true I') (consNat r α')) 0) = g (r + 1) := by
        simp only [g, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [iterAct_comm_act]; rfl
      have hprev : iterAct CM 0 r (if r = 0 then 0 else c (consBool true I') (consNat (r - 1) α')) = g r := by
        cases r with
        | zero => simp [g, iterAct]
        | succ r => simp [g]
      rw [hact, hprev, neg_sub]
    rw [hneg, htel]
    have hg0 : g 0 = 0 := rfl
    have hgB : g (B + 1) = 0 := by
      simp only [g, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hcB : c (consBool true I') (consNat B α') = 0 := hB _ _ ⟨0, Nat.le_refl B⟩
      rw [hcB, iterAct_zero]
    rw [hg0, hgB, sub_self, neg_zero]
  unfold εStep
  have heq_lhs : sumNat (B + 1) (fun r =>
      iterAct CM 0 r (kosDiffAll CM c (consBool false I') (consNat r α'))) =
      sumNat (B + 1) (fun r =>
        sumFin n (fun k =>
          iterAct CM 0 r
            (if I' k then 0
             else
               kosSign I' k •
                 (CM.act (c (consBool false (setBit I' k true)) (consNat r α')) k.succ -
                   if α' k = 0 then 0
                   else c (consBool false (setBit I' k true)) (consNat r (decCoord α' k)))))) := by
    calc
      sumNat (B + 1) (fun r => iterAct CM 0 r (kosDiffAll CM c (consBool false I') (consNat r α')))
          = sumNat (B + 1) (fun r =>
              iterAct CM 0 r
                (CM.act (c (consBool true I') (consNat r α')) 0 -
                  if r = 0 then 0 else c (consBool true I') (consNat (r - 1) α')) +
              iterAct CM 0 r
                (sumFin n (fun k =>
                  if I' k then 0
                  else
                    kosSign I' k •
                      (CM.act (c (consBool false (setBit I' k true)) (consNat r α')) k.succ -
                        if α' k = 0 then 0
                        else c (consBool false (setBit I' k true)) (consNat r (decCoord α' k)))))) := by
            apply sumNat_congr; intro r _; rw [hsplit r, iterAct_add]
      _ = 0 + sumNat (B + 1) (fun r =>
            sumFin n (fun k =>
              iterAct CM 0 r
                (if I' k then 0
                 else
                   kosSign I' k •
                     (CM.act (c (consBool false (setBit I' k true)) (consNat r α')) k.succ -
                       if α' k = 0 then 0
                       else c (consBool false (setBit I' k true)) (consNat r (decCoord α' k)))))) := by
            rw [sumNat_add, hzero_part]
            congr 1
            apply sumNat_congr; intro r _
            rw [← sumFin_map (iterAct CM 0 r) (iterAct_add CM _ r)]
      _ = _ := zero_add _
  rw [heq_lhs, sumNat_swap_fin]
  unfold kosDiffAll
  apply sumFin_congr
  intro k
  by_cases hIk : I' k = true
  · rw [if_pos hIk]
    refine (sumNat_congr ?_).trans (sumNat_zero (B + 1))
    intro r _; rw [if_pos hIk, iterAct_zero]
  · rw [if_neg hIk]
    rw [← sumNat_map (fun x => (restrictCM CM).act x k) (fun x y => (restrictCM CM).act_add x y k)]
    have hsub_nat : ∀ (f g : Nat → M),
        sumNat (B + 1) f - (if α' k = 0 then 0 else sumNat (B + 1) g) =
          sumNat (B + 1) (fun r => f r - if α' k = 0 then 0 else g r) := by
      intro f g
      by_cases hαk : α' k = 0
      · rw [if_pos hαk, sub_zero]; exact sumNat_congr (fun r _ => by rw [if_pos hαk, sub_zero])
      · rw [if_neg hαk, sub_eq_add_neg,
            ← sumNat_map (fun x => -x) (fun x y => by rw [neg_add_rev, add_comm]), ← sumNat_add]
        exact sumNat_congr (fun r _ => by rw [if_neg hαk, sub_eq_add_neg])
    rw [hsub_nat]
    rw [← sumNat_map (fun x => kosSign I' k • x) (fun x y => zsmul_add x y _)]
    apply sumNat_congr
    intro r _
    rw [if_neg hIk, map_kosSign_smul _ (iterAct_add CM _ r), map_sub_of_add _ (iterAct_add CM _ r),
        iterAct_comm_act]
    congr 2
    by_cases hαk : α' k = 0
    · rw [if_pos hαk, if_pos hαk, iterAct_zero]
    · rw [if_neg hαk, if_neg hαk]

private lemma sStep_chainMap {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (c' : KosChain n M)
    (I : Fin (n + 1) → Bool) (α : Fin (n + 1) → Nat) :
    kosDiffAll CM (sStep c') I α = sStep (kosDiffAll (restrictCM CM) c') I α := by
  unfold kosDiffAll sStep
  rw [sumFin_succ]
  by_cases hI0 : I 0 = true
  · rw [if_pos hI0, zero_add]
    have hnot : ¬(I 0 = false ∧ α 0 = 0) := fun h => by rw [hI0] at h; exact Bool.noConfusion h.1
    rw [if_neg hnot]
    refine (sumFin_congr ?_).trans (sumFin_zero n)
    intro k
    by_cases hIk : I k.succ = true
    · rw [if_pos hIk]
    · rw [if_neg hIk]
      have hset0 : setBit I k.succ true 0 = true := by
        unfold setBit; rw [if_neg (Ne.symm (Fin.succ_ne_zero k)), hI0]
      have hnotk : ¬(setBit I k.succ true 0 = false ∧ α 0 = 0) :=
        fun h => by rw [hset0] at h; exact Bool.noConfusion h.1
      rw [if_neg hnotk, CM.act_zero]
      have h2 : (if α k.succ = 0 then (0 : M)
          else if setBit I k.succ true 0 = false ∧ decCoord α k.succ 0 = 0 then
            c' (tailBool (setBit I k.succ true)) (tailNat (decCoord α k.succ))
          else 0) = 0 := by
        split
        · rfl
        · rw [if_neg (fun h => by rw [hset0] at h; exact Bool.noConfusion h.1)]
      rw [h2, sub_zero, zsmul_zero]
  · have hI0_f : I 0 = false := Bool.eq_false_iff.mpr hI0
    have hset0 : setBit I 0 true 0 = true := by unfold setBit; rw [if_pos rfl]
    rw [if_neg hI0]
    have hnot0 : ¬(setBit I 0 true 0 = false ∧ α 0 = 0) :=
      fun h => by rw [hset0] at h; exact Bool.noConfusion h.1
    rw [if_neg hnot0, CM.act_zero]
    have h02 : (if α 0 = 0 then (0 : M)
        else if setBit I 0 true 0 = false ∧ decCoord α 0 0 = 0 then
          c' (tailBool (setBit I 0 true)) (tailNat (decCoord α 0))
        else 0) = 0 := by
      split
      · rfl
      · rw [if_neg (fun h => by rw [hset0] at h; exact Bool.noConfusion h.1)]
    rw [h02, sub_zero, zsmul_zero, zero_add]
    by_cases hα0 : α 0 = 0
    · rw [if_pos ⟨hI0_f, hα0⟩]
      apply sumFin_congr
      intro k
      have hIk : I k.succ = tailBool I k := rfl
      have hαk : α k.succ = tailNat α k := rfl
      rw [hIk, hαk]
      have hsign : kosSign I k.succ = kosSign (tailBool I) k := by
        have hcons : I = consBool false (tailBool I) := by rw [← hI0_f]; exact (consBool_tail I).symm
        conv_lhs => rw [hcons]
        rw [kosSign_consBool_succ]
        simp
      rw [hsign]
      by_cases htIk : tailBool I k = true
      · rw [if_pos htIk, if_pos htIk]
      · rw [if_neg htIk, if_neg htIk]
        have hsetk0 : setBit I k.succ true 0 = false := by
          unfold setBit; rw [if_neg (Ne.symm (Fin.succ_ne_zero k)), hI0_f]
        have hdeck0 : decCoord α k.succ 0 = 0 := by
          unfold decCoord; rw [if_neg (Ne.symm (Fin.succ_ne_zero k)), hα0]
        have htail_set : tailBool (setBit I k.succ true) = setBit (tailBool I) k true := by
          funext j; unfold tailBool setBit
          have hiff : j.succ = k.succ ↔ j = k := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
          by_cases hjk : j = k
          · rw [if_pos (hiff.mpr hjk), if_pos hjk]
          · rw [if_neg (fun h => hjk (hiff.mp h)), if_neg hjk]
        have htail_dec : tailNat (decCoord α k.succ) = decCoord (tailNat α) k := by
          funext j; unfold tailNat decCoord
          have hiff : j.succ = k.succ ↔ j = k := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
          by_cases hjk : j = k
          · rw [if_pos (hiff.mpr hjk), if_pos hjk]
          · rw [if_neg (fun h => hjk (hiff.mp h)), if_neg hjk]
        rw [if_pos ⟨hsetk0, hα0⟩, htail_set]
        congr 2
        by_cases hαk0 : tailNat α k = 0
        · rw [if_pos hαk0, if_pos hαk0]
        · rw [if_neg hαk0, if_neg hαk0, if_pos ⟨hsetk0, hdeck0⟩, htail_dec]
    · rw [if_neg (fun h => hα0 h.2)]
      refine (sumFin_congr ?_).trans (sumFin_zero n)
      intro k
      by_cases hIk : I k.succ = true
      · rw [if_pos hIk]
      · rw [if_neg hIk, if_neg (fun h => hα0 h.2), CM.act_zero]
        have hdeck0 : decCoord α k.succ 0 ≠ 0 := by
          unfold decCoord; rw [if_neg (Ne.symm (Fin.succ_ne_zero k))]; exact hα0
        have h2 : (if α k.succ = 0 then (0 : M)
            else if setBit I k.succ true 0 = false ∧ decCoord α k.succ 0 = 0 then
              c' (tailBool (setBit I k.succ true)) (tailNat (decCoord α k.succ))
            else 0) = 0 := by
          split
          · rfl
          · rw [if_neg (fun h => hdeck0 h.2)]
        rw [h2, sub_zero, zsmul_zero]

private lemma hStep_homotopy {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (B : Nat) (c : KosChain (n + 1) M)
    (hB : HasBound c B) (I : Fin (n + 1) → Bool) (α : Fin (n + 1) → Nat) :
    kosDiffAll CM (hStep CM B c) I α + hStep CM B (kosDiffAll CM c) I α =
      c I α - sStep (εStep CM B c) I α := by
  by_cases hI0 : I 0 = true
  · -- Case 1: I 0 = true
    have hs0 : sStep (εStep CM B c) I α = 0 := by
      unfold sStep; rw [if_neg (fun h => by rw [hI0] at h; exact Bool.noConfusion h.1)]
    rw [hs0, sub_zero]
    have hlhs1 : kosDiffAll CM (hStep CM B c) I α =
        sumFin n (fun k =>
          if I k.succ then 0
          else
            kosSign I k.succ •
              (CM.act (hStep CM B c (setBit I k.succ true) α) k.succ -
                if α k.succ = 0 then 0
                else hStep CM B c (setBit I k.succ true) (decCoord α k.succ))) := by
      unfold kosDiffAll; rw [sumFin_succ, if_pos hI0, zero_add]
    have hsplit : ∀ j, kosDiffAll CM c (setBit I 0 false) (addCoord0 α (j + 1)) =
        (CM.act (c I (addCoord0 α (j + 1))) 0 - c I (addCoord0 α j)) +
        sumFin n (fun k =>
          if I k.succ then 0
          else
            (-kosSign I k.succ) •
              (CM.act (c (setBit (setBit I 0 false) k.succ true) (addCoord0 α (j + 1))) k.succ -
                if α k.succ = 0 then 0
                else c (setBit (setBit I 0 false) k.succ true)
                  (addCoord0 (decCoord α k.succ) (j + 1)))) := by
      intro j
      unfold kosDiffAll; rw [sumFin_succ]
      have hI0f : setBit I 0 false 0 = false := by unfold setBit; rw [if_pos rfl]
      have hsign0 : kosSign (setBit I 0 false) 0 = 1 := rfl
      have hset00 : setBit (setBit I 0 false) 0 true = I := by
        rw [setBit_zero_eq]
        have ht : tailBool (setBit I 0 false) = tailBool I := by
          funext i; unfold tailBool setBit; rw [if_neg (Fin.succ_ne_zero i)]
        rw [ht, ← hI0, consBool_tail]
      have hα0ne : addCoord0 α (j + 1) 0 ≠ 0 := by
        unfold addCoord0 consNat; change α 0 + (j + 1) ≠ 0; omega
      have hdec00 : decCoord (addCoord0 α (j + 1)) 0 = addCoord0 α j := by
        rw [decCoord_zero_eq]; unfold addCoord0 consNat tailNat
        funext i; refine Fin.cases ?_ (fun _ => rfl) i
        change α 0 + (j + 1) - 1 = α 0 + j; omega
      rw [hI0f, hsign0, hset00, hdec00, if_neg Bool.false_ne_true, if_neg hα0ne, one_zsmul]
      congr 1
      apply sumFin_congr
      intro k
      have hIk : setBit I 0 false k.succ = I k.succ := by
        unfold setBit; rw [if_neg (Fin.succ_ne_zero k)]
      have hαk : addCoord0 α (j + 1) k.succ = α k.succ := rfl
      have hsignk : kosSign (setBit I 0 false) k.succ = -kosSign I k.succ := by
        rw [setBit_zero_eq, kosSign_consBool_succ]
        have hcons : I = consBool true (tailBool I) := by rw [← hI0]; exact (consBool_tail I).symm
        conv_rhs => rw [hcons]
        rw [kosSign_consBool_succ]; simp
      have hdeck : decCoord (addCoord0 α (j + 1)) k.succ = addCoord0 (decCoord α k.succ) (j + 1) := by
        unfold addCoord0; rw [decCoord_succ_consNat]
        have h0 : decCoord α k.succ 0 = α 0 := by
          unfold decCoord; rw [if_neg (Ne.symm (Fin.succ_ne_zero k))]
        have ht : tailNat (decCoord α k.succ) = decCoord (tailNat α) k := by
          funext i; unfold tailNat decCoord
          have hiff : i.succ = k.succ ↔ i = k := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
          by_cases hik : i = k
          · rw [if_pos (hiff.mpr hik), if_pos hik]
          · rw [if_neg (fun h => hik (hiff.mp h)), if_neg hik]
        rw [h0, ht]
      rw [hIk, hαk, hsignk, hdeck]
    have htel0 : -sumNat B (fun j =>
        iterAct CM 0 j (CM.act (c I (addCoord0 α (j + 1))) 0 - c I (addCoord0 α j))) =
        c I α := by
      let g : Nat → M := fun j => iterAct CM 0 j (c I (addCoord0 α j))
      have ht := sumNat_telescope B g
      have heq : -sumNat B (fun j =>
          iterAct CM 0 j (CM.act (c I (addCoord0 α (j + 1))) 0 - c I (addCoord0 α j))) =
          sumNat B (fun j => g j - g (j + 1)) := by
        rw [← sumNat_map (fun x => -x) (fun x y => by rw [neg_add_rev, add_comm])]
        apply sumNat_congr; intro j _
        rw [map_sub_of_add _ (iterAct_add CM _ j), neg_sub]
        have hact : iterAct CM 0 j (CM.act (c I (addCoord0 α (j + 1))) 0) = g (j + 1) := by
          rw [iterAct_comm_act]; rfl
        rw [hact]
      rw [heq, ht]
      have hg0 : g 0 = c I α := by
        simp only [g, iterAct, addCoord0, Nat.add_zero]; rw [consNat_tail]
      have hgB : g B = 0 := by
        simp only [g]
        have hcB : c I (addCoord0 α B) = 0 :=
          hB _ _ ⟨0, by unfold addCoord0 consNat; change B ≤ α 0 + B; omega⟩
        rw [hcB, iterAct_zero]
      rw [hg0, hgB, sub_zero]
    have hcancel : -sumNat B (fun j =>
        iterAct CM 0 j
          (sumFin n (fun k =>
            if I k.succ then 0
            else
              (-kosSign I k.succ) •
                (CM.act (c (setBit (setBit I 0 false) k.succ true) (addCoord0 α (j + 1))) k.succ -
                  if α k.succ = 0 then 0
                  else c (setBit (setBit I 0 false) k.succ true)
                    (addCoord0 (decCoord α k.succ) (j + 1)))))) =
        -kosDiffAll CM (hStep CM B c) I α := by
      rw [hlhs1]; congr 1
      have hstep1 : sumNat B (fun j =>
          iterAct CM 0 j
            (sumFin n (fun k =>
              if I k.succ then 0
              else
                (-kosSign I k.succ) •
                  (CM.act (c (setBit (setBit I 0 false) k.succ true) (addCoord0 α (j + 1))) k.succ -
                    if α k.succ = 0 then 0
                    else c (setBit (setBit I 0 false) k.succ true)
                      (addCoord0 (decCoord α k.succ) (j + 1)))))) =
          sumFin n (fun k =>
            sumNat B (fun j =>
              iterAct CM 0 j
                (if I k.succ then 0
                 else
                   (-kosSign I k.succ) •
                     (CM.act (c (setBit (setBit I 0 false) k.succ true) (addCoord0 α (j + 1))) k.succ -
                       if α k.succ = 0 then 0
                       else c (setBit (setBit I 0 false) k.succ true)
                         (addCoord0 (decCoord α k.succ) (j + 1)))))) := by
        rw [← sumNat_swap_fin]
        apply sumNat_congr; intro j _
        rw [← sumFin_map (iterAct CM 0 j) (iterAct_add CM _ j)]
      rw [hstep1]
      apply sumFin_congr
      intro k
      by_cases hIk : I k.succ = true
      · rw [if_pos hIk]
        refine (sumNat_congr ?_).trans (sumNat_zero B)
        intro j _; rw [if_pos hIk, iterAct_zero]
      · rw [if_neg hIk]
        have hsetk0 : setBit I k.succ true 0 = true := by
          unfold setBit; rw [if_neg (Ne.symm (Fin.succ_ne_zero k)), hI0]
        have hcomm_set : setBit (setBit I 0 false) k.succ true =
            setBit (setBit I k.succ true) 0 false :=
          setBit_comm I 0 k.succ false true (Ne.symm (Fin.succ_ne_zero k))
        unfold hStep
        rw [if_pos hsetk0, if_pos hsetk0]
        rw [map_neg_of_add (fun x => CM.act x k.succ) (fun x y => CM.act_add x y k.succ)]
        have hif_neg : (if α k.succ = 0 then (0 : M)
            else -sumNat B (fun j => iterAct CM 0 j
              (c (setBit (setBit I k.succ true) 0 false)
                (addCoord0 (decCoord α k.succ) (j + 1))))) =
            -(if α k.succ = 0 then 0
              else sumNat B (fun j => iterAct CM 0 j
                (c (setBit (setBit I k.succ true) 0 false)
                  (addCoord0 (decCoord α k.succ) (j + 1))))) := by
          split <;> simp
        rw [hif_neg]
        have hneg_sub : ∀ (a b : M), -a - -b = -(a - b) := by
          intro a b; rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
        rw [hneg_sub, zsmul_neg, ← neg_zsmul]
        rw [← sumNat_map (fun x => CM.act x k.succ) (fun x y => CM.act_add x y k.succ)]
        have hsub_nat : ∀ (f g : Nat → M),
            sumNat B f - (if α k.succ = 0 then 0 else sumNat B g) =
              sumNat B (fun j => f j - if α k.succ = 0 then 0 else g j) := by
          intro f g
          by_cases hαk : α k.succ = 0
          · rw [if_pos hαk, sub_zero]; exact sumNat_congr (fun j _ => by rw [if_pos hαk, sub_zero])
          · rw [if_neg hαk, sub_eq_add_neg,
                ← sumNat_map (fun x => -x) (fun x y => by rw [neg_add_rev, add_comm]), ← sumNat_add]
            exact sumNat_congr (fun j _ => by rw [if_neg hαk, sub_eq_add_neg])
        rw [hsub_nat]
        rw [← sumNat_map (fun x => (-kosSign I k.succ) • x) (fun x y => zsmul_add x y _)]
        apply sumNat_congr; intro j _
        rw [if_neg hIk, hcomm_set]
        have hsmul_it : iterAct CM 0 j ((-kosSign I k.succ) •
            (CM.act (c (setBit (setBit I k.succ true) 0 false) (addCoord0 α (j + 1))) k.succ -
              if α k.succ = 0 then 0
              else c (setBit (setBit I k.succ true) 0 false)
                (addCoord0 (decCoord α k.succ) (j + 1)))) =
            (-kosSign I k.succ) •
              iterAct CM 0 j
                (CM.act (c (setBit (setBit I k.succ true) 0 false) (addCoord0 α (j + 1))) k.succ -
                  if α k.succ = 0 then 0
                  else c (setBit (setBit I k.succ true) 0 false)
                    (addCoord0 (decCoord α k.succ) (j + 1))) := by
          rw [neg_zsmul, neg_zsmul, map_neg_of_add _ (iterAct_add CM _ j),
              map_kosSign_smul _ (iterAct_add CM _ j)]
        rw [hsmul_it]
        congr 1
        rw [map_sub_of_add _ (iterAct_add CM _ j), iterAct_comm_act]
        congr 1
        by_cases hαk : α k.succ = 0
        · rw [if_pos hαk, if_pos hαk, iterAct_zero]
        · rw [if_neg hαk, if_neg hαk]
    have hhstep : hStep CM B (kosDiffAll CM c) I α = c I α + -kosDiffAll CM (hStep CM B c) I α := by
      conv_lhs => unfold hStep
      rw [if_pos hI0]
      have hre : sumNat B (fun j =>
          iterAct CM 0 j (kosDiffAll CM c (setBit I 0 false) (addCoord0 α (j + 1)))) =
          sumNat B (fun j =>
            iterAct CM 0 j (CM.act (c I (addCoord0 α (j + 1))) 0 - c I (addCoord0 α j))) +
          sumNat B (fun j =>
            iterAct CM 0 j
              (sumFin n (fun k =>
                if I k.succ then 0
                else
                  (-kosSign I k.succ) •
                    (CM.act (c (setBit (setBit I 0 false) k.succ true) (addCoord0 α (j + 1))) k.succ -
                      if α k.succ = 0 then 0
                      else c (setBit (setBit I 0 false) k.succ true)
                        (addCoord0 (decCoord α k.succ) (j + 1)))))) := by
        rw [← sumNat_add]
        apply sumNat_congr; intro j _; rw [hsplit j, iterAct_add]
      rw [hre, neg_add_rev, add_comm, htel0, hcancel]
    rw [hhstep]
    calc
      kosDiffAll CM (hStep CM B c) I α + (c I α + -kosDiffAll CM (hStep CM B c) I α)
          = c I α + (kosDiffAll CM (hStep CM B c) I α + -kosDiffAll CM (hStep CM B c) I α) := by ac_rfl
      _ = c I α := by rw [add_neg_cancel, add_zero]
  · -- Case 2: I 0 = false
    have hI0_f : I 0 = false := Bool.eq_false_iff.mpr hI0
    have hh2 : hStep CM B (kosDiffAll CM c) I α = 0 := by unfold hStep; rw [if_neg hI0]
    rw [hh2, add_zero]
    have hdiff_only0 : kosDiffAll CM (hStep CM B c) I α =
        CM.act (hStep CM B c (setBit I 0 true) α) 0 -
          if α 0 = 0 then 0 else hStep CM B c (setBit I 0 true) (decCoord α 0) := by
      unfold kosDiffAll; rw [sumFin_succ]
      have hsign0 : kosSign I 0 = 1 := rfl
      rw [if_neg hI0, hsign0, one_zsmul]
      have htail0 : sumFin n (fun k =>
          if I k.succ then 0
          else
            kosSign I k.succ •
              (CM.act (hStep CM B c (setBit I k.succ true) α) k.succ -
                if α k.succ = 0 then 0
                else hStep CM B c (setBit I k.succ true) (decCoord α k.succ))) = 0 := by
        refine (sumFin_congr ?_).trans (sumFin_zero n)
        intro k
        by_cases hIk : I k.succ = true
        · rw [if_pos hIk]
        · have hsetk0 : setBit I k.succ true 0 = false := by
            unfold setBit; rw [if_neg (Ne.symm (Fin.succ_ne_zero k)), hI0_f]
          unfold hStep
          rw [if_neg hIk, if_neg (by rw [hsetk0]; exact Bool.false_ne_true), CM.act_zero]
          have h2 : (if α k.succ = 0 then (0 : M)
              else if setBit I k.succ true 0 = true then
                -sumNat B (fun j => iterAct CM 0 j
                  (c (setBit (setBit I k.succ true) 0 false) (addCoord0 (decCoord α k.succ) (j + 1))))
              else 0) = 0 := by
            split
            · rfl
            · rw [if_neg (by rw [hsetk0]; exact Bool.false_ne_true)]
          rw [h2, sub_zero, zsmul_zero]
      rw [htail0, add_zero]
    rw [hdiff_only0]
    have hset00 : setBit I 0 true 0 = true := by unfold setBit; rw [if_pos rfl]
    have hset0f : setBit (setBit I 0 true) 0 false = I := by
      rw [setBit_zero_eq]
      have ht : tailBool (setBit I 0 true) = tailBool I := by
        funext i; unfold tailBool setBit; rw [if_neg (Fin.succ_ne_zero i)]
      rw [ht, ← hI0_f, consBool_tail]
    unfold hStep
    rw [if_pos hset00, if_pos hset00, hset0f]
    rw [map_neg_of_add (fun x => CM.act x 0) (fun x y => CM.act_add x y 0)]
    rw [← sumNat_map (fun x => CM.act x 0) (fun x y => CM.act_add x y 0)]
    by_cases hα0 : α 0 = 0
    · rw [if_pos hα0, sub_zero]
      unfold sStep εStep
      rw [if_pos ⟨hI0_f, hα0⟩]
      have hconsI : consBool false (tailBool I) = I := by rw [← hI0_f, consBool_tail]
      have hshift : ∀ (m : Nat) (f : Nat → M),
          sumNat (m + 1) f = f 0 + sumNat m (fun j => f (j + 1)) := by
        intro m f
        induction m with
        | zero => simp only [sumNat, zero_add, add_zero]
        | succ m ih => unfold sumNat; dsimp only; rw [ih, add_assoc]
      rw [hshift]
      have hf0 : iterAct CM 0 0 (c (consBool false (tailBool I)) (consNat 0 (tailNat α))) = c I α := by
        have hconsα : consNat 0 (tailNat α) = α := by rw [← hα0, consNat_tail]
        rw [hconsI, hconsα]; rfl
      rw [hf0]
      have htail_eq : sumNat B (fun j =>
          iterAct CM 0 (j + 1) (c (consBool false (tailBool I)) (consNat (j + 1) (tailNat α)))) =
          sumNat B (fun j => CM.act (iterAct CM 0 j (c I (addCoord0 α (j + 1)))) 0) := by
        apply sumNat_congr; intro j _
        rw [hconsI]
        have hαj : addCoord0 α (j + 1) = consNat (j + 1) (tailNat α) := by
          unfold addCoord0; rw [hα0, zero_add]
        rw [hαj]; rfl
      rw [htail_eq]
      have hsub_can : ∀ (a b : M), -b = a - (a + b) := by
        intro a b
        rw [sub_eq_add_neg, neg_add_rev, add_comm (-b), ← add_assoc, add_neg_cancel, zero_add]
      exact hsub_can _ _
    · have hs0 : sStep (εStep CM B c) I α = 0 := by
        unfold sStep; rw [if_neg (fun h => hα0 h.2)]
      rw [hs0, sub_zero, if_neg hα0]
      have hneg_sub : ∀ (a b : M), -a - -b = b - a := by
        intro a b; rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, add_comm]
      rw [hneg_sub]
      let g : Nat → M := fun j => iterAct CM 0 j (c I (addCoord0 α j))
      have ht := sumNat_telescope B g
      have heq : sumNat B (fun j =>
          iterAct CM 0 j (c I (addCoord0 (decCoord α 0) (j + 1)))) -
          sumNat B (fun j => CM.act (iterAct CM 0 j (c I (addCoord0 α (j + 1)))) 0) =
          sumNat B (fun j => g j - g (j + 1)) := by
        rw [sub_eq_add_neg, ← sumNat_map (fun x => -x) (fun x y => by rw [neg_add_rev, add_comm]),
            ← sumNat_add]
        apply sumNat_congr; intro j _
        rw [sub_eq_add_neg]
        congr 1
        have hαj : addCoord0 (decCoord α 0) (j + 1) = addCoord0 α j := by
          unfold addCoord0; rw [decCoord_zero_eq]
          have h0 : consNat (α 0 - 1) (tailNat α) 0 + (j + 1) = α 0 + j := by
            change (α 0 - 1) + (j + 1) = α 0 + j; omega
          have htl : tailNat (consNat (α 0 - 1) (tailNat α)) = tailNat α := rfl
          rw [h0, htl]
        rw [hαj]
      rw [heq, ht]
      have hg0 : g 0 = c I α := by
        simp only [g, iterAct, addCoord0, Nat.add_zero]; rw [consNat_tail]
      have hgB : g B = 0 := by
        simp only [g]
        have hcB : c I (addCoord0 α B) = 0 :=
          hB _ _ ⟨0, by unfold addCoord0 consNat; change B ≤ α 0 + B; omega⟩
        rw [hcB, iterAct_zero]
      rw [hg0, hgB, sub_zero]

private lemma part4_ind :
    ∀ (n : Nat) (M : Type) [AddCommGroup M] (CM : CommDerivMod n M) (B : Nat),
      ∃ (ε : KosChain n M → M) (s : M → KosChain n M) (H : KosChain n M → KosChain n M),
        (∀ m, ε (s m) = m) ∧
        (∀ c, HasBound c B → ε (kosDiffAll CM c) = 0) ∧
        (∀ c, HasBound c B → ∀ I α,
          kosDiffAll CM (H c) I α + H (kosDiffAll CM c) I α = c I α - s (ε c) I α) ∧
        (∀ c, (∀ α, c (fun _ => false) α = 0) → ε c = 0) ∧
        (∀ I α, H (fun _ _ => 0) I α = 0) ∧
        (∀ I α, s 0 I α = 0) := by
  intro n
  induction n with
  | zero =>
    intro M _ CM B
    refine ⟨fun c => c Fin.elim0 Fin.elim0, fun m _ _ => m, fun _ _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m; rfl
    · intro c _; rfl
    · intro c _ I α
      have hI : I = Fin.elim0 := funext (fun i => Fin.elim0 i)
      have hα : α = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst hI; subst hα
      unfold kosDiffAll sumFin; simp
    · intro c hc
      have hI : (Fin.elim0 : Fin 0 → Bool) = (fun _ => false) := funext (fun i => Fin.elim0 i)
      rw [hI]; exact hc Fin.elim0
    · intro _ _; rfl
    · intro _ _; rfl
  | succ n ih =>
    intro M _ CM B
    rcases ih M (restrictCM CM) B with ⟨εn, sn, Hn, hεs, hεd, hhom, hε0, hH0, hs0⟩
    refine ⟨fun c => εn (εStep CM B c), fun m => sStep (sn m),
      fun c I α => hStep CM B c I α + sStep (Hn (εStep CM B c)) I α, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      dsimp only
      have h1 : εStep CM B (sStep (sn m)) = sn m := by
        funext I' α'; exact εStep_sStep CM B (sn m) I' α'
      rw [h1, hεs]
    · intro c hB
      dsimp only
      have h1 : εStep CM B (kosDiffAll CM c) = kosDiffAll (restrictCM CM) (εStep CM B c) := by
        funext I' α'; exact εStep_chainMap CM B c hB I' α'
      rw [h1]
      exact hεd (εStep CM B c) (εStep_hasBound CM B c hB)
    · intro c hB I α
      dsimp only
      have hdiff_add : ∀ (c₁ c₂ : KosChain (n + 1) M) I α,
          kosDiffAll CM (fun I' α' => c₁ I' α' + c₂ I' α') I α =
            kosDiffAll CM c₁ I α + kosDiffAll CM c₂ I α := by
        intro c₁ c₂ I α
        unfold kosDiffAll
        rw [← sumFin_add]
        apply sumFin_congr
        intro k
        by_cases hIk : I k = true
        · rw [if_pos hIk, if_pos hIk, if_pos hIk, add_zero]
        · rw [if_neg hIk, if_neg hIk, if_neg hIk, ← zsmul_add, CM.act_add]
          congr 1
          by_cases hαk : α k = 0
          · rw [if_pos hαk, if_pos hαk, if_pos hαk, sub_zero, sub_zero, sub_zero]
          · rw [if_neg hαk, if_neg hαk, if_neg hαk, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                neg_add_rev]
            ac_rfl
      rw [hdiff_add]
      have h1 : kosDiffAll CM (sStep (Hn (εStep CM B c))) I α =
          sStep (kosDiffAll (restrictCM CM) (Hn (εStep CM B c))) I α :=
        sStep_chainMap CM (Hn (εStep CM B c)) I α
      have h2 : εStep CM B (kosDiffAll CM c) = kosDiffAll (restrictCM CM) (εStep CM B c) := by
        funext I' α'; exact εStep_chainMap CM B c hB I' α'
      rw [h1, h2]
      have hstep_hom := hStep_homotopy CM B c hB I α
      have hs_add : ∀ (a b : KosChain n M),
          sStep a I α + sStep b I α = sStep (fun I' α' => a I' α' + b I' α') I α := by
        intro a b; unfold sStep; split <;> simp
      have hn_hom : sStep (kosDiffAll (restrictCM CM) (Hn (εStep CM B c))) I α +
          sStep (Hn (kosDiffAll (restrictCM CM) (εStep CM B c))) I α =
          sStep (εStep CM B c) I α - sStep (sn (εn (εStep CM B c))) I α := by
        rw [hs_add]
        unfold sStep
        split
        · exact hhom (εStep CM B c) (εStep_hasBound CM B c hB) (tailBool I) (tailNat α)
        · exact (sub_self 0).symm
      calc
        kosDiffAll CM (hStep CM B c) I α +
            sStep (kosDiffAll (restrictCM CM) (Hn (εStep CM B c))) I α +
            (hStep CM B (kosDiffAll CM c) I α +
              sStep (Hn (kosDiffAll (restrictCM CM) (εStep CM B c))) I α)
            = (kosDiffAll CM (hStep CM B c) I α + hStep CM B (kosDiffAll CM c) I α) +
              (sStep (kosDiffAll (restrictCM CM) (Hn (εStep CM B c))) I α +
                sStep (Hn (kosDiffAll (restrictCM CM) (εStep CM B c))) I α) := by ac_rfl
        _ = (c I α - sStep (εStep CM B c) I α) +
              (sStep (εStep CM B c) I α - sStep (sn (εn (εStep CM B c))) I α) := by
            rw [hstep_hom, hn_hom]
        _ = c I α - sStep (sn (εn (εStep CM B c))) I α := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
            calc
              c I α + -sStep (εStep CM B c) I α +
                  (sStep (εStep CM B c) I α + -sStep (sn (εn (εStep CM B c))) I α)
                  = c I α + (-sStep (εStep CM B c) I α + sStep (εStep CM B c) I α) +
                    -sStep (sn (εn (εStep CM B c))) I α := by ac_rfl
              _ = c I α + -sStep (sn (εn (εStep CM B c))) I α := by
                rw [neg_add_cancel, add_zero]
    · intro c hc
      dsimp only
      apply hε0
      intro α'
      unfold εStep
      refine (sumNat_congr ?_).trans (sumNat_zero (B + 1))
      intro r _
      have hfalse : consBool false (fun _ : Fin n => false) = (fun _ : Fin (n + 1) => false) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hfalse, hc, iterAct_zero]
    · intro I α
      dsimp only
      have hh0 : hStep CM B (fun _ _ => 0) I α = 0 := by
        unfold hStep
        by_cases hI0 : I 0 = true
        · rw [if_pos hI0]
          have hsum0 : sumNat B (fun j => iterAct CM 0 j 0) = 0 :=
            (sumNat_congr (fun j _ => iterAct_zero CM _ j)).trans (sumNat_zero B)
          rw [hsum0, neg_zero]
        · rw [if_neg hI0]
      have hεz : εStep CM B (fun _ _ => 0) = (fun _ _ => 0) := by
        funext I' α'
        unfold εStep
        exact (sumNat_congr (fun r _ => iterAct_zero CM _ r)).trans (sumNat_zero (B + 1))
      rw [hh0, hεz, zero_add]
      unfold sStep
      split
      · exact hH0 _ _
      · rfl
    · intro I α
      dsimp only
      unfold sStep
      split
      · exact hs0 _ _
      · rfl

private lemma popcount_false : ∀ n, popcount (fun _ : Fin n => false) = 0
  | 0 => rfl
  | n + 1 => by
    unfold popcount
    simpa using popcount_false n

private theorem part4_proof : Part4 := by
  intro n M _ CM B
  rcases part4_ind n M CM B with ⟨ε, s, H, hεs, hεd, hhom, hε0, hH0, hs0⟩
  refine ⟨ε, s, H, hεs, hεd, hhom, ?_⟩
  intro c p hB hdeg hcyc
  refine ⟨H c, ?_⟩
  intro I α
  have h1 := hhom c hB I α
  have hHc0 : H (kosDiffAll CM c) I α = 0 := by
    have hz : kosDiffAll CM c = fun _ _ => 0 := funext (fun I' => funext (fun α' => hcyc I' α'))
    rw [hz]
    exact hH0 I α
  have hεc0 : ε c = 0 := by
    apply hε0
    intro α'
    apply hdeg
    rw [popcount_false n]
    exact Nat.zero_ne_add_one p
  have hsc0 : s (ε c) I α = 0 := by
    rw [hεc0]
    exact hs0 I α
  rw [hHc0, hsc0, add_zero, sub_zero] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_412058.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
