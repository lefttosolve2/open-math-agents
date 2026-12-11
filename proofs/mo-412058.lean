import OMAStatements.S_mo_412058
import Mathlib.Tactic.Abel

open OMA.S_mo_412058

namespace OMA.P_mo_412058

section Helpers

lemma add_map_zero {G H : Type} [AddCommGroup G] [AddCommGroup H] (L : G → H)
    (hL : ∀ x y, L (x + y) = L x + L y) : L 0 = 0 := by
  have h := hL 0 0
  rw [add_zero] at h
  have h2 : 0 + L 0 = L 0 + L 0 := by rw [zero_add]; exact h
  exact (add_right_cancel h2).symm

lemma add_map_neg {G H : Type} [AddCommGroup G] [AddCommGroup H] (L : G → H)
    (hL : ∀ x y, L (x + y) = L x + L y) (x : G) : L (-x) = -L x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hL, neg_add_cancel, add_map_zero L hL]

lemma add_map_sub {G H : Type} [AddCommGroup G] [AddCommGroup H] (L : G → H)
    (hL : ∀ x y, L (x + y) = L x + L y) (x y : G) : L (x - y) = L x - L y := by
  rw [sub_eq_add_neg, hL, add_map_neg L hL, ← sub_eq_add_neg]

lemma add_map_zsmul {G H : Type} [AddCommGroup G] [AddCommGroup H] (L : G → H)
    (hL : ∀ x y, L (x + y) = L x + L y) (z : Int) (x : G) : L (z • x) = z • L x := by
  have hnat : ∀ n : Nat, L ((n : Int) • x) = (n : Int) • L x := by
    intro n
    induction n with
    | zero => simp [add_map_zero L hL]
    | succ n ih =>
        have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [hn, add_zsmul, one_zsmul, hL, ih, add_zsmul, one_zsmul]
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
      change L (Int.negSucc n • x) = Int.negSucc n • L x
      rw [negSucc_zsmul, negSucc_zsmul, add_map_neg L hL, ← natCast_zsmul, hnat (n + 1), natCast_zsmul]

lemma sumFin_congr {G : Type} [AddCommGroup G] {n : Nat} {f g : Fin n → G}
    (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  have : f = g := funext h
  rw [this]

lemma sumFin_zero_fn {G : Type} [AddCommGroup G] (n : Nat) :
    sumFin n (fun _ => (0 : G)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (0 : G) + sumFin n (fun _ => (0 : G)) = 0
      rw [ih, add_zero]

lemma sumFin_add {G : Type} [AddCommGroup G] (n : Nat) (f g : Fin n → G) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, zsmul_zero]
  | succ n ih =>
      change (f ⟨0, Nat.zero_lt_succ n⟩ + g ⟨0, Nat.zero_lt_succ n⟩) +
        sumFin n (fun i => f i.succ + g i.succ) =
        (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)) +
        (g ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => g i.succ))
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      abel

lemma sumFin_neg {G : Type} [AddCommGroup G] (n : Nat) (f : Fin n → G) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => simp [sumFin, zsmul_zero]
  | succ n ih =>
      change -f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => -f i.succ) =
        -(f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ))
      rw [ih (fun i => f i.succ)]
      abel

lemma sumFin_sub {G : Type} [AddCommGroup G] (n : Nat) (f g : Fin n → G) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  simp only [sub_eq_add_neg]
  rw [sumFin_add, sumFin_neg]

lemma sumFin_zsmul {G : Type} [AddCommGroup G] (n : Nat) (z : Int) (f : Fin n → G) :
    sumFin n (fun i => z • f i) = z • sumFin n f := by
  induction n with
  | zero => simp [sumFin, zsmul_zero]
  | succ n ih =>
      change z • f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => z • f i.succ) =
        z • (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ))
      rw [ih (fun i => f i.succ), zsmul_add]

lemma sumFin_map {G H : Type} [AddCommGroup G] [AddCommGroup H] (L : G → H)
    (hL : ∀ x y, L (x + y) = L x + L y) (n : Nat) (f : Fin n → G) :
    L (sumFin n f) = sumFin n (fun i => L (f i)) := by
  induction n with
  | zero => exact add_map_zero L hL
  | succ n ih =>
      change L (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)) =
        L (f ⟨0, Nat.zero_lt_succ n⟩) + sumFin n (fun i => L (f i.succ))
      rw [hL, ih (fun i => f i.succ)]

lemma sumFin_comm {G : Type} [AddCommGroup G] (n m : Nat) (f : Fin n → Fin m → G) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
      sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [sumFin]
      rw [sumFin_zero_fn]
  | succ n ih =>
      change sumFin m (fun j => f ⟨0, Nat.zero_lt_succ n⟩ j) +
          sumFin n (fun i => sumFin m (fun j => f i.succ j)) =
        sumFin m (fun j => f ⟨0, Nat.zero_lt_succ n⟩ j + sumFin n (fun i => f i.succ j))
      rw [ih (fun i j => f i.succ j), ← sumFin_add]

lemma sumFin_diag_pair {G : Type} [AddCommGroup G] (n : Nat) (f : Fin n → Fin n → G)
    (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, i ≠ j → f i j + f j i = 0) :
    sumFin n (fun i => sumFin n (fun j => f i j)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (f ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ +
          sumFin n (fun j => f ⟨0, Nat.zero_lt_succ n⟩ j.succ)) +
        sumFin n (fun i => f i.succ ⟨0, Nat.zero_lt_succ n⟩ +
          sumFin n (fun j => f i.succ j.succ)) = 0
      rw [hdiag ⟨0, Nat.zero_lt_succ n⟩, zero_add]
      rw [sumFin_add n (fun i => f i.succ ⟨0, Nat.zero_lt_succ n⟩)
        (fun i => sumFin n (fun j => f i.succ j.succ))]
      have hpair : sumFin n (fun j => f ⟨0, Nat.zero_lt_succ n⟩ j.succ) +
          sumFin n (fun i => f i.succ ⟨0, Nat.zero_lt_succ n⟩) = 0 := by
        rw [← sumFin_add]
        have hz : sumFin n (fun j => f ⟨0, Nat.zero_lt_succ n⟩ j.succ +
            f j.succ ⟨0, Nat.zero_lt_succ n⟩) = sumFin n (fun _ => (0 : G)) := by
          apply sumFin_congr
          intro j
          apply hsym
          exact (Fin.succ_ne_zero j).symm
        rw [hz, sumFin_zero_fn]
      have hsub : sumFin n (fun i => sumFin n (fun j => f i.succ j.succ)) = 0 := by
        apply ih (fun i j => f i.succ j.succ)
        · intro i; exact hdiag i.succ
        · intro i j hij
          apply hsym
          intro h
          apply hij
          exact Fin.succ_inj.mp h
      rw [hsub, add_zero, hpair]

lemma sumFin_telescope {G : Type} [AddCommGroup G] (m : Nat) (g : Nat → G) :
    sumFin m (fun j => g (j.val + 1) - g j.val) = g m - g 0 := by
  induction m generalizing g with
  | zero => simp [sumFin, zsmul_zero]
  | succ m ih =>
      change (g (0 + 1) - g 0) + sumFin m (fun j => g (j.val + 1 + 1) - g (j.val + 1)) =
        g (m + 1) - g 0
      have h := ih (fun k => g (k + 1))
      rw [h]
      abel

end Helpers

section Part1Proof

lemma part1 : Part1 := by
  intro R D Θ M G _ _ _ _ _ A MM F F1
  have emb_comm : ∀ ξ f, A.emb ξ * A.ι f = A.ι f * A.emb ξ + A.ι (A.actR ξ f) := by
    intro ξ f
    rw [sub_eq_iff_eq_add.mp (A.emb_comm_R ξ f), add_comm]
  have emb_brack : ∀ ξ₁ ξ₂, A.emb ξ₁ * A.emb ξ₂ = A.emb ξ₂ * A.emb ξ₁ + A.emb (A.bracket ξ₁ ξ₂) := by
    intro ξ₁ ξ₂
    rw [sub_eq_iff_eq_add.mp (A.emb_bracket ξ₁ ξ₂), add_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m f ξ P s
    unfold kosDiff1Sign
    have h1 : F.eval (MM.rmul m (A.emb ξ)) (A.ι f * P) =
        F.eval (MM.rmul m (A.ι f * A.emb ξ)) P + F.eval m (A.ι (A.actR ξ f) * P) := by
      rw [← F.balanced, ← MM.rmul_mul, emb_comm, MM.rmul_add_right, F.add_left, F.balanced]
    have h2 : F.eval m (A.emb ξ * (A.ι f * P)) =
        F.eval m (A.ι f * A.emb ξ * P) + F.eval m (A.ι (A.actR ξ f) * P) := by
      rw [← mul_assoc, emb_comm, add_mul, F.add_right]
    rw [h1, h2, A.emb_smul, zsmul_add, one_add_zsmul]
    abel
  · intro m f ξ P
    constructor
    · unfold kosDiff1
      rw [← MM.rmul_mul, F.balanced, ← mul_assoc, ← A.emb_smul]
    · have hk : ∀ m' ξ' P', kosDiff1 A MM F m' ξ' P' = kosDiff1Sign A MM F (-1) m' ξ' P' := by
        intro m' ξ' P'
        unfold kosDiff1 kosDiff1Sign
        rw [neg_one_zsmul, ← sub_eq_add_neg]
      have h1 : kosDiff1Sign A MM F (-1) m ξ (A.ι f * P) -
          kosDiff1Sign A MM F (-1) m (A.smulΘ f ξ) P =
          (1 + (-1 : Int)) • F.eval m (A.ι (A.actR ξ f) * P) := by
        unfold kosDiff1Sign
        have h1a : F.eval (MM.rmul m (A.emb ξ)) (A.ι f * P) =
            F.eval (MM.rmul m (A.ι f * A.emb ξ)) P + F.eval m (A.ι (A.actR ξ f) * P) := by
          rw [← F.balanced, ← MM.rmul_mul, emb_comm, MM.rmul_add_right, F.add_left, F.balanced]
        have h2a : F.eval m (A.emb ξ * (A.ι f * P)) =
            F.eval m (A.ι f * A.emb ξ * P) + F.eval m (A.ι (A.actR ξ f) * P) := by
          rw [← mul_assoc, emb_comm, add_mul, F.add_right]
        rw [h1a, h2a, A.emb_smul, zsmul_add, neg_one_zsmul, neg_one_zsmul]
        have h0 : (1 + (-1 : Int)) = 0 := by omega
        rw [h0, zero_zsmul]
        abel
      have hz : (1 + (-1 : Int)) • F.eval m (A.ι (A.actR ξ f) * P) = 0 := by simp
      rw [hz] at h1
      rw [hk, hk]
      exact (sub_eq_zero.mp h1).symm
  · intro m ξ P
    unfold kosAug0
    rw [MM.rmul_mul, sub_self]
  · intro m ξ P
    unfold kosDiff2
    rw [A.bracket_self, F1.zero_ξ]
    abel
  · intro m ξ₁ ξ₂ P
    unfold kosDiff1
    rw [← MM.rmul_mul, ← MM.rmul_mul]
    rw [emb_brack ξ₁ ξ₂, MM.rmul_add_right, F.add_left]
    have hmul : A.emb ξ₁ * (A.emb ξ₂ * P) =
        A.emb ξ₂ * (A.emb ξ₁ * P) + A.emb (A.bracket ξ₁ ξ₂) * P := by
      rw [← mul_assoc, emb_brack ξ₁ ξ₂, add_mul, mul_assoc]
    rw [hmul, F.add_right]
    abel

end Part1Proof

section Part2Proof

lemma part2 : Part2 := by
  intro R D Θ M G _ _ _ _ _ A MM F0 F1 actG h_add h_sub h_F0 h_F1
  refine ⟨?_, ?_, ?_⟩
  · intro m P Q
    unfold kosAug0
    exact MM.rmul_mul m P Q
  · intro m ξ P Q
    unfold kosDiff1
    rw [h_sub, h_F0, h_F0, mul_assoc]
  · intro m ξ₁ ξ₂ P Q
    unfold kosDiff2
    rw [h_sub, h_add, h_sub, h_sub, h_F1, h_F1, h_F1, h_F1, h_F1, mul_assoc, mul_assoc]

end Part2Proof

section Part3Proof

lemma setBit_self {n : Nat} (I : Fin n → Bool) (k : Fin n) (b : Bool) :
    setBit I k b k = b := by
  simp [setBit]

lemma setBit_ne {n : Nat} (I : Fin n → Bool) {k i : Fin n} (b : Bool) (h : i ≠ k) :
    setBit I k b i = I i := by
  simp [setBit, h]

lemma setBit_comm {n : Nat} (I : Fin n → Bool) {k₁ k₂ : Fin n} (h : k₁ ≠ k₂) (b₁ b₂ : Bool) :
    setBit (setBit I k₁ b₁) k₂ b₂ = setBit (setBit I k₂ b₂) k₁ b₁ := by
  funext i
  by_cases h1 : i = k₁ <;> by_cases h2 : i = k₂
  · subst h1; exact absurd h2 h
  · subst h1; simp [setBit, h2, Ne.symm h2]
  · subst h2; simp [setBit, h1, Ne.symm h1]
  · simp [setBit, h1, h2]

lemma decCoord_ne {n : Nat} (α : Fin n → Nat) {k i : Fin n} (h : i ≠ k) :
    decCoord α k i = α i := by
  simp [decCoord, h]

lemma decCoord_comm {n : Nat} (α : Fin n → Nat) (k₁ k₂ : Fin n) :
    decCoord (decCoord α k₁) k₂ = decCoord (decCoord α k₂) k₁ := by
  funext i
  by_cases h12 : k₁ = k₂
  · subst h12; rfl
  · by_cases h1 : i = k₁ <;> by_cases h2 : i = k₂
    · subst h1; exact absurd h2 h12
    · subst h1; simp [decCoord, h12, Ne.symm h12]
    · subst h2; simp [decCoord, h12, Ne.symm h12]
    · simp [decCoord, h1, h2]

lemma countBefore_setBit_true_of_lt : {n : Nat} → (I : Fin n → Bool) → {k₁ k₂ : Fin n} →
    k₁.val < k₂.val → I k₁ = false →
    countBefore (setBit I k₁ true) k₂ = countBefore I k₂ + 1
  | 0, _, k₁, _, _, _ => Fin.elim0 k₁
  | _ + 1, _, ⟨0, _⟩, ⟨0, _⟩, hlt, _ => by change 0 < 0 at hlt; omega
  | n + 1, I, ⟨0, _⟩, ⟨j₂ + 1, hj₂⟩, _, hI => by
      change (if setBit I ⟨0, Nat.zero_lt_succ n⟩ true ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          countBefore (fun (i : Fin n) => setBit I ⟨0, Nat.zero_lt_succ n⟩ true i.succ)
            ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩ =
        ((if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          countBefore (fun (i : Fin n) => I i.succ) ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩) + 1
      have htail : (fun (i : Fin n) => setBit I ⟨0, Nat.zero_lt_succ n⟩ true i.succ) =
          (fun (i : Fin n) => I i.succ) := by
        funext i
        exact setBit_ne I true (Fin.succ_ne_zero i)
      rw [setBit_self, hI, htail]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
  | _ + 1, _, ⟨j₁ + 1, _⟩, ⟨0, _⟩, hlt, _ => by change j₁ + 1 < 0 at hlt; omega
  | n + 1, I, ⟨j₁ + 1, hj₁⟩, ⟨j₂ + 1, hj₂⟩, hlt, hI => by
      have hlt' : j₁ < j₂ := Nat.lt_of_succ_lt_succ hlt
      change (if setBit I ⟨j₁ + 1, hj₁⟩ true ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          countBefore (fun (i : Fin n) => setBit I ⟨j₁ + 1, hj₁⟩ true i.succ)
            ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩ =
        ((if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          countBefore (fun (i : Fin n) => I i.succ) ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩) + 1
      have h0 : setBit I ⟨j₁ + 1, hj₁⟩ true ⟨0, Nat.zero_lt_succ n⟩ = I ⟨0, Nat.zero_lt_succ n⟩ :=
        setBit_ne I true (fun h => Nat.zero_ne_add_one _ (congrArg Fin.val h))
      have htail : (fun (i : Fin n) => setBit I ⟨j₁ + 1, hj₁⟩ true i.succ) =
          setBit (fun (i : Fin n) => I i.succ) ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩ true := by
        funext i
        by_cases hi : i = ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩
        · have his : i.succ = ⟨j₁ + 1, hj₁⟩ := by rw [hi]; rfl
          rw [his, setBit_self, hi, setBit_self]
        · have his : i.succ ≠ ⟨j₁ + 1, hj₁⟩ := by
            intro heq; apply hi; ext; exact Nat.succ.inj (congrArg Fin.val heq)
          rw [setBit_ne I true his, setBit_ne (fun x => I x.succ) true hi]
      have hI' : (fun (i : Fin n) => I i.succ) ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩ = false := hI
      rw [h0, htail, countBefore_setBit_true_of_lt (fun i => I i.succ) hlt' hI']
      omega

lemma countBefore_setBit_true_of_gt : {n : Nat} → (I : Fin n → Bool) → {k₁ k₂ : Fin n} →
    k₂.val < k₁.val →
    countBefore (setBit I k₁ true) k₂ = countBefore I k₂
  | 0, _, k₁, _, _ => Fin.elim0 k₁
  | _ + 1, _, _, ⟨0, _⟩, _ => rfl
  | _ + 1, _, ⟨0, _⟩, ⟨j₂ + 1, _⟩, hlt => by change j₂ + 1 < 0 at hlt; omega
  | _ + 1, I, ⟨j₁ + 1, hj₁⟩, ⟨j₂ + 1, hj₂⟩, hlt => by
      have hlt' : j₂ < j₁ := Nat.lt_of_succ_lt_succ hlt
      change (if setBit I ⟨j₁ + 1, hj₁⟩ true ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
          countBefore (fun i => setBit I ⟨j₁ + 1, hj₁⟩ true i.succ)
            ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩ =
        (if I ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
          countBefore (fun i => I i.succ) ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩
      have h0 : setBit I ⟨j₁ + 1, hj₁⟩ true ⟨0, Nat.zero_lt_succ _⟩ = I ⟨0, Nat.zero_lt_succ _⟩ :=
        setBit_ne I true (fun h => Nat.zero_ne_add_one _ (congrArg Fin.val h))
      have htail : (fun i => setBit I ⟨j₁ + 1, hj₁⟩ true i.succ) =
          setBit (fun i => I i.succ) ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩ true := by
        funext i
        by_cases hi : i = ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩
        · have his : i.succ = ⟨j₁ + 1, hj₁⟩ := by rw [hi]; rfl
          rw [his, setBit_self, hi, setBit_self]
        · have his : i.succ ≠ ⟨j₁ + 1, hj₁⟩ := by
            intro heq; apply hi; ext; exact Nat.succ.inj (congrArg Fin.val heq)
          rw [setBit_ne I true his, setBit_ne (fun x => I x.succ) true hi]
      rw [h0, htail, countBefore_setBit_true_of_gt (fun i => I i.succ) hlt']

lemma kosSign_pair_sum {n : Nat} (I : Fin n → Bool) {k₁ k₂ : Fin n}
    (hne : k₁ ≠ k₂) (h1 : I k₁ = false) (h2 : I k₂ = false) :
    kosSign I k₁ * kosSign (setBit I k₁ true) k₂ +
      kosSign I k₂ * kosSign (setBit I k₂ true) k₁ = 0 := by
  rcases Nat.lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · have hc1 := countBefore_setBit_true_of_lt I hlt h1
    have hc2 := countBefore_setBit_true_of_gt I hlt (k₁ := k₂) (k₂ := k₁)
    unfold kosSign
    rw [hc1, hc2]
    have hm : (countBefore I k₂ + 1) % 2 = 0 ↔ countBefore I k₂ % 2 ≠ 0 := by omega
    by_cases p1 : countBefore I k₁ % 2 = 0 <;> by_cases p2 : countBefore I k₂ % 2 = 0 <;>
      simp [p1, p2, hm]
  · exact absurd (Fin.ext heq) hne
  · have hc1 := countBefore_setBit_true_of_gt I hgt
    have hc2 := countBefore_setBit_true_of_lt I hgt h2
    unfold kosSign
    rw [hc1, hc2]
    have hm : (countBefore I k₁ + 1) % 2 = 0 ↔ countBefore I k₁ % 2 ≠ 0 := by omega
    by_cases p1 : countBefore I k₁ % 2 = 0 <;> by_cases p2 : countBefore I k₂ % 2 = 0 <;>
      simp [p1, p2, hm]

lemma popcount_setBit_true : {n : Nat} → (I : Fin n → Bool) → (k : Fin n) →
    I k = false → popcount (setBit I k true) = popcount I + 1
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, I, ⟨0, _⟩, hI => by
      change (if setBit I ⟨0, Nat.zero_lt_succ n⟩ true ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          popcount (fun (i : Fin n) => setBit I ⟨0, Nat.zero_lt_succ n⟩ true i.succ) =
        ((if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + popcount (fun (i : Fin n) => I i.succ)) + 1
      have htail : (fun (i : Fin n) => setBit I ⟨0, Nat.zero_lt_succ n⟩ true i.succ) =
          (fun (i : Fin n) => I i.succ) := by
        funext i; exact setBit_ne I true (Fin.succ_ne_zero i)
      rw [setBit_self, hI, htail]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
  | n + 1, I, ⟨j + 1, hj⟩, hI => by
      change (if setBit I ⟨j + 1, hj⟩ true ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          popcount (fun (i : Fin n) => setBit I ⟨j + 1, hj⟩ true i.succ) =
        ((if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + popcount (fun (i : Fin n) => I i.succ)) + 1
      have h0 : setBit I ⟨j + 1, hj⟩ true ⟨0, Nat.zero_lt_succ n⟩ = I ⟨0, Nat.zero_lt_succ n⟩ :=
        setBit_ne I true (fun h => Nat.zero_ne_add_one _ (congrArg Fin.val h))
      have htail : (fun i => setBit I ⟨j + 1, hj⟩ true i.succ) =
          setBit (fun i => I i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ true := by
        funext i
        by_cases hi : i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        · have his : i.succ = ⟨j + 1, hj⟩ := by rw [hi]; rfl
          rw [his, setBit_self, hi, setBit_self]
        · have his : i.succ ≠ ⟨j + 1, hj⟩ := by
            intro heq; apply hi; ext; exact Nat.succ.inj (congrArg Fin.val heq)
          rw [setBit_ne I true his, setBit_ne (fun x => I x.succ) true hi]
      rw [h0, htail, popcount_setBit_true (fun i => I i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hI]
      omega

lemma popcount_deRhamDual : {n : Nat} → (I : Fin n → Bool) →
    popcount (deRhamDual I) + popcount I = n
  | 0, _ => rfl
  | n + 1, I => by
      change ((if deRhamDual I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          popcount (fun i => deRhamDual I i.succ)) +
        ((if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + popcount (fun i => I i.succ)) = n + 1
      have htail : (fun i => deRhamDual I i.succ) = deRhamDual (fun i => I i.succ) := rfl
      rw [htail]
      have ih := popcount_deRhamDual (fun i => I i.succ)
      have h0 : (if deRhamDual I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          (if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 1 := by
        have hi0 : I ⟨0, Nat.zero_lt_succ n⟩ = I 0 := rfl
        simp only [deRhamDual, hi0]
        cases I 0 <;> simp
      omega

lemma kosDiffAll_sq {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (c : KosChain n M) (I : Fin n → Bool) (α : Fin n → Nat) :
    kosDiffAll CM (kosDiffAll CM c) I α = 0 := by
  let term : Fin n → Fin n → M := fun k₁ k₂ =>
    if I k₁ then 0
    else if (setBit I k₁ true) k₂ then 0
    else (kosSign I k₁ * kosSign (setBit I k₁ true) k₂) •
      (CM.act (CM.act (c (setBit (setBit I k₁ true) k₂ true) α) k₂) k₁ -
        (if α k₂ = 0 then 0 else CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₂)) k₁) -
        ((if α k₁ = 0 then 0 else CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₁)) k₂) -
          (if α k₁ = 0 then 0 else
            if (decCoord α k₁) k₂ = 0 then 0 else
              c (setBit (setBit I k₁ true) k₂ true) (decCoord (decCoord α k₁) k₂))))
  have hexpand : kosDiffAll CM (kosDiffAll CM c) I α =
      sumFin n (fun k₁ => sumFin n (fun k₂ => term k₁ k₂)) := by
    unfold kosDiffAll
    apply sumFin_congr
    intro k₁
    by_cases hI1 : I k₁ = true
    · simp only [term, hI1, ↓reduceIte]
      rw [sumFin_zero_fn]
    · have hI1f : I k₁ = false := Bool.eq_false_iff.mpr hI1
      simp only [term, hI1f, Bool.false_eq_true, ↓reduceIte]
      have hact : CM.act (sumFin n (fun k₂ =>
          if (setBit I k₁ true) k₂ then 0
          else kosSign (setBit I k₁ true) k₂ •
            (CM.act (c (setBit (setBit I k₁ true) k₂ true) α) k₂ -
              (if α k₂ = 0 then 0 else c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₂))))) k₁ =
          sumFin n (fun k₂ =>
            if (setBit I k₁ true) k₂ then 0
            else kosSign (setBit I k₁ true) k₂ •
              (CM.act (CM.act (c (setBit (setBit I k₁ true) k₂ true) α) k₂) k₁ -
                (if α k₂ = 0 then 0 else
                  CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₂)) k₁))) := by
        rw [sumFin_map (fun x => CM.act x k₁) (fun x y => CM.act_add x y k₁)]
        apply sumFin_congr
        intro k₂
        by_cases hI2 : (setBit I k₁ true) k₂ = true
        · simp [hI2, CM.act_zero]
        · have hI2f : (setBit I k₁ true) k₂ = false := Bool.eq_false_iff.mpr hI2
          simp only [hI2f, Bool.false_eq_true, ↓reduceIte]
          rw [add_map_zsmul (fun x => CM.act x k₁) (fun x y => CM.act_add x y k₁)]
          rw [add_map_sub (fun x => CM.act x k₁) (fun x y => CM.act_add x y k₁)]
          congr 2
          by_cases ha2 : α k₂ = 0 <;> simp [ha2, CM.act_zero]
      have hdec : (if α k₁ = 0 then (0 : M)
          else sumFin n (fun k₂ =>
            if (setBit I k₁ true) k₂ then 0
            else kosSign (setBit I k₁ true) k₂ •
              (CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₁)) k₂ -
                (if (decCoord α k₁) k₂ = 0 then 0 else
                  c (setBit (setBit I k₁ true) k₂ true) (decCoord (decCoord α k₁) k₂))))) =
          sumFin n (fun k₂ =>
            if (setBit I k₁ true) k₂ then 0
            else kosSign (setBit I k₁ true) k₂ •
              ((if α k₁ = 0 then 0 else
                  CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₁)) k₂) -
                (if α k₁ = 0 then 0 else
                  if (decCoord α k₁) k₂ = 0 then 0 else
                    c (setBit (setBit I k₁ true) k₂ true) (decCoord (decCoord α k₁) k₂)))) := by
        by_cases ha1 : α k₁ = 0
        · simp only [ha1, ↓reduceIte, sub_self, zsmul_zero, ite_self]
          exact (sumFin_zero_fn n).symm
        · simp only [ha1, ↓reduceIte]
      rw [hact, hdec, ← sumFin_sub, ← sumFin_zsmul]
      apply sumFin_congr
      intro k₂
      by_cases hI2 : (setBit I k₁ true) k₂ = true
      · simp [hI2, zsmul_zero]
      · have hI2f : (setBit I k₁ true) k₂ = false := Bool.eq_false_iff.mpr hI2
        simp only [hI2f, Bool.false_eq_true, ↓reduceIte, ← zsmul_sub, ← mul_zsmul]
  rw [hexpand]
  apply sumFin_diag_pair
  · intro k
    by_cases hIk : I k = true
    · simp [term, hIk]
    · simp [term, hIk, setBit_self]
  · intro k₁ k₂ hne
    by_cases hI1 : I k₁ = true
    · have h21 : (setBit I k₂ true) k₁ = true := by rw [setBit_ne I true hne, hI1]
      simp [term, hI1, h21]
    · by_cases hI2 : I k₂ = true
      · have h12 : (setBit I k₁ true) k₂ = true := by rw [setBit_ne I true hne.symm, hI2]
        simp [term, hI2, h12]
      · have hI1f : I k₁ = false := Bool.eq_false_iff.mpr hI1
        have hI2f : I k₂ = false := Bool.eq_false_iff.mpr hI2
        have h12f : (setBit I k₁ true) k₂ = false := by rw [setBit_ne I true hne.symm]; exact hI2f
        have h21f : (setBit I k₂ true) k₁ = false := by rw [setBit_ne I true hne]; exact hI1f
        simp only [term, hI1f, hI2f, h12f, h21f, Bool.false_eq_true, ↓reduceIte]
        have hIeq : setBit (setBit I k₁ true) k₂ true = setBit (setBit I k₂ true) k₁ true :=
          setBit_comm I hne true true
        have ha12 : (decCoord α k₁) k₂ = α k₂ := decCoord_ne α hne.symm
        have ha21 : (decCoord α k₂) k₁ = α k₁ := decCoord_ne α hne
        have hadec : decCoord (decCoord α k₁) k₂ = decCoord (decCoord α k₂) k₁ :=
          decCoord_comm α k₁ k₂
        have hcomm : CM.act (CM.act (c (setBit (setBit I k₂ true) k₁ true) α) k₂) k₁ =
            CM.act (CM.act (c (setBit (setBit I k₂ true) k₁ true) α) k₁) k₂ :=
          CM.act_comm _ k₂ k₁
        let body : M :=
          CM.act (CM.act (c (setBit (setBit I k₂ true) k₁ true) α) k₁) k₂ -
            (if α k₂ = 0 then 0 else
              CM.act (c (setBit (setBit I k₂ true) k₁ true) (decCoord α k₂)) k₁) -
            ((if α k₁ = 0 then 0 else
                CM.act (c (setBit (setBit I k₂ true) k₁ true) (decCoord α k₁)) k₂) -
              (if α k₁ = 0 then 0 else
                if α k₂ = 0 then 0 else
                  c (setBit (setBit I k₂ true) k₁ true) (decCoord (decCoord α k₂) k₁)))
        have hb1 : CM.act (CM.act (c (setBit (setBit I k₁ true) k₂ true) α) k₂) k₁ -
            (if α k₂ = 0 then 0 else
              CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₂)) k₁) -
            ((if α k₁ = 0 then 0 else
                CM.act (c (setBit (setBit I k₁ true) k₂ true) (decCoord α k₁)) k₂) -
              (if α k₁ = 0 then 0 else
                if (decCoord α k₁) k₂ = 0 then 0 else
                  c (setBit (setBit I k₁ true) k₂ true) (decCoord (decCoord α k₁) k₂))) = body := by
          rw [hIeq, ha12, hadec, hcomm]
        have hb2 : CM.act (CM.act (c (setBit (setBit I k₂ true) k₁ true) α) k₁) k₂ -
            (if α k₁ = 0 then 0 else
              CM.act (c (setBit (setBit I k₂ true) k₁ true) (decCoord α k₁)) k₂) -
            ((if α k₂ = 0 then 0 else
                CM.act (c (setBit (setBit I k₂ true) k₁ true) (decCoord α k₂)) k₁) -
              (if α k₂ = 0 then 0 else
                if (decCoord α k₂) k₁ = 0 then 0 else
                  c (setBit (setBit I k₂ true) k₁ true) (decCoord (decCoord α k₂) k₁))) = body := by
          rw [ha21]
          by_cases ha1 : α k₁ = 0 <;> by_cases ha2 : α k₂ = 0 <;> simp [body, ha1, ha2] <;> abel
        rw [hb1, hb2, ← add_zsmul, kosSign_pair_sum I hne hI1f hI2f, zero_zsmul]

lemma kosDiffAll_map {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (c : KosChain n M) (L : M → M)
    (hL_add : ∀ x y, L (x + y) = L x + L y)
    (hL_comm : ∀ x k, L (CM.act x k) = CM.act (L x) k)
    (I : Fin n → Bool) (α : Fin n → Nat) :
    kosDiffAll CM (fun I' α' => L (c I' α')) I α = L (kosDiffAll CM c I α) := by
  unfold kosDiffAll
  rw [sumFin_map L hL_add]
  apply sumFin_congr
  intro k
  by_cases hIk : I k = true
  · simp [hIk, add_map_zero L hL_add]
  · have hIkf : I k = false := Bool.eq_false_iff.mpr hIk
    simp only [hIkf, Bool.false_eq_true, ↓reduceIte]
    rw [add_map_zsmul L hL_add, add_map_sub L hL_add, hL_comm]
    congr 2
    by_cases hak : α k = 0 <;> simp [hak, add_map_zero L hL_add]

lemma part3 : Part3 := by
  intro n M _ CM c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact kosDiffAll_sq CM c
  · intro p hc I α hne
    unfold kosDiffAll
    have hz : sumFin n (fun k =>
        if I k then 0
        else kosSign I k •
          (CM.act (c (setBit I k true) α) k -
            (if α k = 0 then 0 else c (setBit I k true) (decCoord α k)))) =
        sumFin n (fun _ => (0 : M)) := by
      apply sumFin_congr
      intro k
      by_cases hIk : I k = true
      · simp [hIk]
      · have hIkf : I k = false := Bool.eq_false_iff.mpr hIk
        have hpop : popcount (setBit I k true) ≠ p + 1 := by
          rw [popcount_setBit_true I k hIkf]
          omega
        simp only [hIkf, Bool.false_eq_true, ↓reduceIte]
        rw [hc _ α hpop, CM.act_zero]
        by_cases hak : α k = 0
        · simp [hak, zsmul_zero]
        · simp only [hak, ↓reduceIte]
          rw [hc _ (decCoord α k) hpop, sub_self, zsmul_zero]
    rw [hz, sumFin_zero_fn]
  · intro r I α
    unfold kosDiffAll kosRmulDeriv
    by_cases har : α r = 0
    · simp only [har, ↓reduceIte, CM.act_zero]
      have hz : sumFin n (fun k =>
          if I k then 0
          else kosSign I k •
            ((0 : M) -
              (if α k = 0 then 0
               else if (decCoord α k) r = 0 then 0
               else c (setBit I k true) (decCoord (decCoord α k) r)))) =
          sumFin n (fun _ => (0 : M)) := by
        apply sumFin_congr
        intro k
        by_cases hIk : I k = true
        · simp [hIk]
        · have hIkf : I k = false := Bool.eq_false_iff.mpr hIk
          simp only [hIkf, Bool.false_eq_true, ↓reduceIte]
          by_cases hkr : k = r
          · subst hkr; simp [har, zsmul_zero]
          · have hdk : (decCoord α k) r = 0 := by rw [decCoord_ne α (Ne.symm hkr)]; exact har
            by_cases hak : α k = 0 <;> simp [hak, hdk, zsmul_zero]
      rw [hz, sumFin_zero_fn]
    · simp only [har, ↓reduceIte]
      apply sumFin_congr
      intro k
      by_cases hIk : I k = true
      · simp [hIk]
      · have hIkf : I k = false := Bool.eq_false_iff.mpr hIk
        simp only [hIkf, Bool.false_eq_true, ↓reduceIte]
        congr 2
        by_cases hkr : k = r
        · subst hkr
          simp only [har, ↓reduceIte, decCoord]
        · have h1 : (decCoord α k) r = α r := decCoord_ne α (Ne.symm hkr)
          have h2 : (decCoord α r) k = α k := decCoord_ne α hkr
          have h3 : decCoord (decCoord α k) r = decCoord (decCoord α r) k := decCoord_comm α k r
          rw [h1, h2, h3]
          simp [har]
  · exact kosDiffAll_map CM c
  · intro I
    constructor
    · funext k; simp [deRhamDual]
    · exact popcount_deRhamDual I
  · intro J α
    unfold twistedDRDiff kosDiffAll
    apply sumFin_congr
    intro k
    have hdual_sb : deRhamDual (setBit J k false) = setBit (deRhamDual J) k true := by
      funext i
      by_cases hik : i = k <;> simp [deRhamDual, setBit, hik]
    by_cases hJk : J k = true
    · have hdk : deRhamDual J k = false := by simp [deRhamDual, hJk]
      simp only [hJk, hdk, ↓reduceIte, Bool.false_eq_true, hdual_sb]
    · have hJkf : J k = false := Bool.eq_false_iff.mpr hJk
      have hdk : deRhamDual J k = true := by simp [deRhamDual, hJkf]
      simp [hJkf, hdk]

end Part3Proof

section Part4Proof

def iterateAct {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) : Nat → M → M
  | 0, m => m
  | t + 1, m => CM.act (iterateAct CM k t m) k

lemma iterateAct_zero {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) (t : Nat) : iterateAct CM k t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [iterateAct, ih, CM.act_zero]

lemma iterateAct_add {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) (t : Nat) (x y : M) :
    iterateAct CM k t (x + y) = iterateAct CM k t x + iterateAct CM k t y := by
  induction t with
  | zero => rfl
  | succ t ih => simp [iterateAct, ih, CM.act_add]

lemma iterateAct_neg {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) (t : Nat) (x : M) :
    iterateAct CM k t (-x) = -iterateAct CM k t x :=
  add_map_neg (iterateAct CM k t) (iterateAct_add CM k t) x

lemma iterateAct_sub {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (k : Fin n) (t : Nat) (x y : M) :
    iterateAct CM k t (x - y) = iterateAct CM k t x - iterateAct CM k t y :=
  add_map_sub (iterateAct CM k t) (iterateAct_add CM k t) x y

lemma iterateAct_comm {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (i j : Fin n) (t : Nat) (m : M) :
    iterateAct CM i t (CM.act m j) = CM.act (iterateAct CM i t m) j := by
  induction t with
  | zero => rfl
  | succ t ih => simp [iterateAct, ih, CM.act_comm]

def tailCM {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) :
    CommDerivMod n M where
  act m i := CM.act m i.succ
  act_add m₁ m₂ i := CM.act_add m₁ m₂ i.succ
  act_zero i := CM.act_zero i.succ
  act_comm m i j := CM.act_comm m i.succ j.succ

def consB {n : Nat} (b : Bool) (I' : Fin n → Bool) : Fin (n + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨j + 1, hj⟩ => I' ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def consN {n : Nat} (a : Nat) (α' : Fin n → Nat) : Fin (n + 1) → Nat
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => α' ⟨j, Nat.lt_of_succ_lt_succ hj⟩

lemma consB_eta {n : Nat} (I : Fin (n + 1) → Bool) :
    consB (I ⟨0, Nat.zero_lt_succ n⟩) (fun i => I i.succ) = I := by
  funext ⟨i, hi⟩
  cases i <;> rfl

lemma consN_eta {n : Nat} (α : Fin (n + 1) → Nat) :
    consN (α ⟨0, Nat.zero_lt_succ n⟩) (fun i => α i.succ) = α := by
  funext ⟨i, hi⟩
  cases i <;> rfl

lemma consB_head {n : Nat} (b : Bool) (I' : Fin n → Bool) :
    consB b I' ⟨0, Nat.zero_lt_succ n⟩ = b := rfl

lemma consB_tail {n : Nat} (b : Bool) (I' : Fin n → Bool) (i : Fin n) :
    consB b I' i.succ = I' i := rfl

lemma consN_head {n : Nat} (a : Nat) (α' : Fin n → Nat) :
    consN a α' ⟨0, Nat.zero_lt_succ n⟩ = a := rfl

lemma consN_tail {n : Nat} (a : Nat) (α' : Fin n → Nat) (i : Fin n) :
    consN a α' i.succ = α' i := rfl

lemma setBit_consB_zero {n : Nat} (b b' : Bool) (I' : Fin n → Bool) :
    setBit (consB b I') ⟨0, Nat.zero_lt_succ n⟩ b' = consB b' I' := by
  funext ⟨i, hi⟩
  cases i <;> simp [setBit, consB]

lemma setBit_consB_succ {n : Nat} (b b' : Bool) (I' : Fin n → Bool) (i : Fin n) :
    setBit (consB b I') i.succ b' = consB b (setBit I' i b') := by
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [setBit, consB, (Fin.succ_ne_zero i).symm]
  | succ j =>
      change (if (⟨j + 1, hj⟩ : Fin (n + 1)) = i.succ then b' else I' ⟨j, Nat.lt_of_succ_lt_succ hj⟩) =
        setBit I' i b' ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      by_cases h : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) = i
      · have hs : (⟨j + 1, hj⟩ : Fin (n + 1)) = i.succ := by rw [← h]; rfl
        simp [setBit, h, hs]
      · have hs : (⟨j + 1, hj⟩ : Fin (n + 1)) ≠ i.succ := by
          intro heq; apply h; ext; exact Nat.succ.inj (congrArg Fin.val heq)
        simp [setBit, h, hs]

lemma decCoord_consN_zero {n : Nat} (a : Nat) (α' : Fin n → Nat) :
    decCoord (consN a α') ⟨0, Nat.zero_lt_succ n⟩ = consN (a - 1) α' := by
  funext ⟨i, hi⟩
  cases i <;> simp [decCoord, consN]

lemma decCoord_consN_succ {n : Nat} (a : Nat) (α' : Fin n → Nat) (i : Fin n) :
    decCoord (consN a α') i.succ = consN a (decCoord α' i) := by
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [decCoord, consN, (Fin.succ_ne_zero i).symm]
  | succ j =>
      change (if (⟨j + 1, hj⟩ : Fin (n + 1)) = i.succ then α' i - 1
          else α' ⟨j, Nat.lt_of_succ_lt_succ hj⟩) =
        decCoord α' i ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      by_cases h : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) = i
      · have hs : (⟨j + 1, hj⟩ : Fin (n + 1)) = i.succ := by rw [← h]; rfl
        simp [decCoord, h, hs]
      · have hs : (⟨j + 1, hj⟩ : Fin (n + 1)) ≠ i.succ := by
          intro heq; apply h; ext; exact Nat.succ.inj (congrArg Fin.val heq)
        simp [decCoord, h, hs]

lemma kosSign_consB_zero {n : Nat} (b : Bool) (I' : Fin n → Bool) :
    kosSign (consB b I') ⟨0, Nat.zero_lt_succ n⟩ = 1 := by
  simp [kosSign, countBefore]

lemma kosSign_consB_false_succ {n : Nat} (I' : Fin n → Bool) (i : Fin n) :
    kosSign (consB false I') i.succ = kosSign I' i := by
  unfold kosSign
  have hc : countBefore (consB false I') i.succ = countBefore I' i := by
    cases i with
    | mk j hj =>
        change (if consB false I' ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
            countBefore (fun x => consB false I' x.succ) ⟨j, hj⟩ =
          countBefore I' ⟨j, hj⟩
        have htail : (fun x => consB false I' x.succ) = I' := rfl
        rw [consB_head, htail]
        simp
  rw [hc]

lemma kosSign_consB_true_succ {n : Nat} (I' : Fin n → Bool) (i : Fin n) :
    kosSign (consB true I') i.succ = -kosSign I' i := by
  unfold kosSign
  have hc : countBefore (consB true I') i.succ = 1 + countBefore I' i := by
    cases i with
    | mk j hj =>
        change (if consB true I' ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
            countBefore (fun x => consB true I' x.succ) ⟨j, hj⟩ =
          1 + countBefore I' ⟨j, hj⟩
        have htail : (fun x => consB true I' x.succ) = I' := rfl
        rw [consB_head, htail]
        simp
  rw [hc]
  by_cases hp : countBefore I' i % 2 = 0
  · have hp' : (1 + countBefore I' i) % 2 ≠ 0 := by omega
    simp [hp, hp']
  · have hp' : (1 + countBefore I' i) % 2 = 0 := by omega
    simp [hp, hp']

lemma kosDiffAll_consB_false {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (c : KosChain (n + 1) M)
    (I' : Fin n → Bool) (a : Nat) (α' : Fin n → Nat) :
    kosDiffAll CM c (consB false I') (consN a α') =
      (CM.act (c (consB true I') (consN a α')) ⟨0, Nat.zero_lt_succ n⟩ -
        (if a = 0 then 0 else c (consB true I') (consN (a - 1) α'))) +
      kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN a β')) I' α' := by
  unfold kosDiffAll
  change (if consB false I' ⟨0, Nat.zero_lt_succ n⟩ then 0
      else kosSign (consB false I') ⟨0, Nat.zero_lt_succ n⟩ •
        (CM.act (c (setBit (consB false I') ⟨0, Nat.zero_lt_succ n⟩ true) (consN a α'))
            ⟨0, Nat.zero_lt_succ n⟩ -
          (if consN a α' ⟨0, Nat.zero_lt_succ n⟩ = 0 then 0
           else c (setBit (consB false I') ⟨0, Nat.zero_lt_succ n⟩ true)
             (decCoord (consN a α') ⟨0, Nat.zero_lt_succ n⟩)))) +
    sumFin n (fun k =>
      if consB false I' k.succ then 0
      else kosSign (consB false I') k.succ •
        (CM.act (c (setBit (consB false I') k.succ true) (consN a α')) k.succ -
          (if consN a α' k.succ = 0 then 0
           else c (setBit (consB false I') k.succ true) (decCoord (consN a α') k.succ)))) = _
  rw [consB_head, consN_head, kosSign_consB_zero, one_zsmul, setBit_consB_zero, decCoord_consN_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply sumFin_congr
  intro k
  rw [consB_tail, consN_tail, kosSign_consB_false_succ, setBit_consB_succ, decCoord_consN_succ]
  rfl

lemma kosDiffAll_consB_true {n : Nat} {M : Type} [AddCommGroup M]
    (CM : CommDerivMod (n + 1) M) (c : KosChain (n + 1) M)
    (I' : Fin n → Bool) (a : Nat) (α' : Fin n → Nat) :
    kosDiffAll CM c (consB true I') (consN a α') =
      -kosDiffAll (tailCM CM) (fun J' β' => c (consB true J') (consN a β')) I' α' := by
  unfold kosDiffAll
  change (if consB true I' ⟨0, Nat.zero_lt_succ n⟩ then 0 else _) +
    sumFin n (fun k =>
      if consB true I' k.succ then 0
      else kosSign (consB true I') k.succ •
        (CM.act (c (setBit (consB true I') k.succ true) (consN a α')) k.succ -
          (if consN a α' k.succ = 0 then 0
           else c (setBit (consB true I') k.succ true) (decCoord (consN a α') k.succ)))) = _
  rw [consB_head]
  simp only [↓reduceIte, zero_add, ← sumFin_neg]
  apply sumFin_congr
  intro k
  rw [consB_tail, consN_tail, kosSign_consB_true_succ, setBit_consB_succ, decCoord_consN_succ]
  by_cases hIk : I' k = true
  · simp [hIk]
  · have hIkf : I' k = false := Bool.eq_false_iff.mpr hIk
    simp only [hIkf, Bool.false_eq_true, ↓reduceIte, neg_zsmul]
    rfl

lemma popcount_consB_false {n : Nat} (I' : Fin n → Bool) :
    popcount (consB false I') = popcount I' := by
  change (if consB false I' ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      popcount (fun i => consB false I' i.succ) = popcount I'
  have htail : (fun i => consB false I' i.succ) = I' := rfl
  rw [consB_head, htail]
  simp

def eps0 {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat)
    (c : KosChain (n + 1) M) : KosChain n M :=
  fun I' α' =>
    sumFin (B + 1) (fun j =>
      iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val (c (consB false I') (consN j.val α')))

def sec0 {n : Nat} {M : Type} [AddCommGroup M] (y : KosChain n M) : KosChain (n + 1) M :=
  fun I α =>
    if !(I ⟨0, Nat.zero_lt_succ n⟩) && α ⟨0, Nat.zero_lt_succ n⟩ = 0 then
      y (fun i => I i.succ) (fun i => α i.succ)
    else 0

def hom0 {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat)
    (c : KosChain (n + 1) M) : KosChain (n + 1) M :=
  fun I α =>
    if I ⟨0, Nat.zero_lt_succ n⟩ then
      -sumFin (B - α ⟨0, Nat.zero_lt_succ n⟩) (fun j =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (c (consB false (fun i => I i.succ))
            (consN (α ⟨0, Nat.zero_lt_succ n⟩ + 1 + j.val) (fun i => α i.succ))))
    else 0

lemma sec0_consB_false_zero {n : Nat} {M : Type} [AddCommGroup M]
    (y : KosChain n M) (I' : Fin n → Bool) (α' : Fin n → Nat) :
    sec0 y (consB false I') (consN 0 α') = y I' α' := by
  simp [sec0]
  rfl

lemma sec0_consB_false_succ {n : Nat} {M : Type} [AddCommGroup M]
    (y : KosChain n M) (I' : Fin n → Bool) (a : Nat) (α' : Fin n → Nat) :
    sec0 y (consB false I') (consN (a + 1) α') = 0 := by
  change (if !(consB false I' ⟨0, Nat.zero_lt_succ n⟩) &&
      consN (a + 1) α' ⟨0, Nat.zero_lt_succ n⟩ = 0 then _ else 0) = 0
  rw [consB_head, consN_head]
  simp

lemma sec0_consB_true {n : Nat} {M : Type} [AddCommGroup M]
    (y : KosChain n M) (I' : Fin n → Bool) (a : Nat) (α' : Fin n → Nat) :
    sec0 y (consB true I') (consN a α') = 0 := by
  change (if !(consB true I' ⟨0, Nat.zero_lt_succ n⟩) &&
      consN a α' ⟨0, Nat.zero_lt_succ n⟩ = 0 then _ else 0) = 0
  rw [consB_head]
  rfl

lemma sec0_zero_fn {n : Nat} {M : Type} [AddCommGroup M] :
    sec0 (fun (_ : Fin n → Bool) (_ : Fin n → Nat) => (0 : M)) = fun _ _ => 0 := by
  funext I α
  simp [sec0]

lemma eps0_zero_fn {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat) :
    eps0 CM B (fun _ _ => (0 : M)) = fun _ _ => 0 := by
  funext I' α'
  unfold eps0
  have hz : sumFin (B + 1) (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val (0 : M)) =
      sumFin (B + 1) (fun _ => (0 : M)) := by
    apply sumFin_congr
    intro j
    exact iterateAct_zero CM ⟨0, Nat.zero_lt_succ n⟩ j.val
  rw [hz, sumFin_zero_fn]

lemma hom0_zero_fn {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat) :
    hom0 CM B (fun _ _ => (0 : M)) = fun _ _ => 0 := by
  funext I α
  unfold hom0
  by_cases hI : I 0 = true
  · have hI' : I ⟨0, Nat.zero_lt_succ n⟩ = true := hI
    simp only [hI', ↓reduceIte]
    have hz : sumFin (B - α ⟨0, Nat.zero_lt_succ n⟩)
        (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val (0 : M)) =
        sumFin (B - α ⟨0, Nat.zero_lt_succ n⟩) (fun _ => (0 : M)) := by
      apply sumFin_congr
      intro j
      exact iterateAct_zero CM ⟨0, Nat.zero_lt_succ n⟩ j.val
    rw [hz, sumFin_zero_fn, neg_zero]
  · have hI' : I ⟨0, Nat.zero_lt_succ n⟩ = false := Bool.eq_false_iff.mpr hI
    simp only [hI', Bool.false_eq_true, ↓reduceIte]

lemma eps0_sec0 {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat)
    (y : KosChain n M) : eps0 CM B (sec0 y) = y := by
  funext I' α'
  unfold eps0
  change iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ 0 (sec0 y (consB false I') (consN 0 α')) +
    sumFin B (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
      (sec0 y (consB false I') (consN (j.val + 1) α'))) = y I' α'
  rw [sec0_consB_false_zero]
  have hrest : sumFin B (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
      (sec0 y (consB false I') (consN (j.val + 1) α'))) = sumFin B (fun _ => (0 : M)) := by
    apply sumFin_congr
    intro j
    rw [sec0_consB_false_succ, iterateAct_zero]
  rw [hrest, sumFin_zero_fn, add_zero]
  rfl

lemma eps0_hasBound {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat)
    (c : KosChain (n + 1) M) (hc : HasBound c B) : HasBound (eps0 CM B c) B := by
  intro I' α' ⟨k, hk⟩
  unfold eps0
  have hz : sumFin (B + 1) (fun j =>
      iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val (c (consB false I') (consN j.val α'))) =
      sumFin (B + 1) (fun _ => (0 : M)) := by
    apply sumFin_congr
    intro j
    have h0 : c (consB false I') (consN j.val α') = 0 :=
      hc (consB false I') (consN j.val α') ⟨k.succ, by rw [consN_tail]; exact hk⟩
    rw [h0, iterateAct_zero]
  rw [hz, sumFin_zero_fn]

lemma kosDiffAll_sumFin {n m : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (f : Fin m → KosChain n M) (I : Fin n → Bool) (α : Fin n → Nat) :
    kosDiffAll CM (fun I' α' => sumFin m (fun j => f j I' α')) I α =
      sumFin m (fun j => kosDiffAll CM (f j) I α) := by
  unfold kosDiffAll
  rw [sumFin_comm]
  apply sumFin_congr
  intro k
  by_cases hIk : I k = true
  · simp [hIk, sumFin_zero_fn]
  · have hIkf : I k = false := Bool.eq_false_iff.mpr hIk
    simp only [hIkf, Bool.false_eq_true, ↓reduceIte]
    rw [sumFin_map (fun x => CM.act x k) (fun x y => CM.act_add x y k)]
    by_cases hak : α k = 0
    · simp only [hak, ↓reduceIte, sub_zero, ← sumFin_zsmul]
    · simp only [hak, ↓reduceIte, ← sumFin_sub, ← sumFin_zsmul]

lemma eps0_kosDiffAll {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M) (B : Nat)
    (c : KosChain (n + 1) M) (hc : HasBound c B) :
    eps0 CM B (kosDiffAll CM c) = kosDiffAll (tailCM CM) (eps0 CM B c) := by
  funext I' α'
  unfold eps0
  have hsplit : sumFin (B + 1) (fun j =>
      iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
        (kosDiffAll CM c (consB false I') (consN j.val α'))) =
      sumFin (B + 1) (fun j =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (CM.act (c (consB true I') (consN j.val α')) ⟨0, Nat.zero_lt_succ n⟩ -
            (if j.val = 0 then 0 else c (consB true I') (consN (j.val - 1) α')))) +
      sumFin (B + 1) (fun j =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN j.val β')) I' α')) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro j
    rw [kosDiffAll_consB_false, iterateAct_add]
  have htel : sumFin (B + 1) (fun j =>
      iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
        (CM.act (c (consB true I') (consN j.val α')) ⟨0, Nat.zero_lt_succ n⟩ -
          (if j.val = 0 then 0 else c (consB true I') (consN (j.val - 1) α')))) = 0 := by
    let g : Nat → M := fun t =>
      if t = 0 then 0 else iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ t (c (consB true I') (consN (t - 1) α'))
    have hmatch : sumFin (B + 1) (fun j =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (CM.act (c (consB true I') (consN j.val α')) ⟨0, Nat.zero_lt_succ n⟩ -
            (if j.val = 0 then 0 else c (consB true I') (consN (j.val - 1) α')))) =
        sumFin (B + 1) (fun j => g (j.val + 1) - g j.val) := by
      apply sumFin_congr
      intro j
      rw [iterateAct_sub]
      have h1 : iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (CM.act (c (consB true I') (consN j.val α')) ⟨0, Nat.zero_lt_succ n⟩) = g (j.val + 1) := by
        simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [iterateAct_comm]
        rfl
      have h2 : iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (if j.val = 0 then 0 else c (consB true I') (consN (j.val - 1) α')) = g j.val := by
        by_cases hj : j.val = 0
        · simp [g, hj, iterateAct_zero]
        · simp [g, hj]
      rw [h1, h2]
    rw [hmatch, sumFin_telescope]
    have hcB : c (consB true I') (consN B α') = 0 :=
      hc (consB true I') (consN B α') ⟨⟨0, Nat.zero_lt_succ n⟩, by rw [consN_head]⟩
    simp [g, hcB, iterateAct_zero]
  have hcomm : sumFin (B + 1) (fun j =>
      iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
        (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN j.val β')) I' α')) =
      kosDiffAll (tailCM CM) (fun J' β' =>
        sumFin (B + 1) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val (c (consB false J') (consN j.val β')))) I' α' := by
    rw [kosDiffAll_sumFin]
    apply sumFin_congr
    intro j
    rw [← kosDiffAll_map (tailCM CM) (fun J' β' => c (consB false J') (consN j.val β'))
      (iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val)
      (iterateAct_add CM ⟨0, Nat.zero_lt_succ n⟩ j.val)
      (fun x k => iterateAct_comm CM ⟨0, Nat.zero_lt_succ n⟩ k.succ j.val x)]
  rw [hsplit, htel, zero_add, hcomm]

lemma kosDiffAll_sec0 {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M)
    (y : KosChain n M) : kosDiffAll CM (sec0 y) = sec0 (kosDiffAll (tailCM CM) y) := by
  funext I α
  rw [← consB_eta I, ← consN_eta α]
  cases hIb : I ⟨0, Nat.zero_lt_succ n⟩
  · cases ha : α ⟨0, Nat.zero_lt_succ n⟩ with
    | zero =>
        rw [kosDiffAll_consB_false, sec0_consB_false_zero]
        have hz1 : sec0 y (consB true (fun i => I i.succ)) (consN 0 (fun i => α i.succ)) = 0 :=
          sec0_consB_true y _ _ _
        rw [hz1, CM.act_zero]
        simp only [↓reduceIte, sub_self, zero_add]
        have hfn : (fun J' β' => sec0 y (consB false J') (consN 0 β')) = y := by
          funext J' β'; exact sec0_consB_false_zero y J' β'
        rw [hfn]
    | succ a' =>
        rw [kosDiffAll_consB_false, sec0_consB_false_succ]
        have hz1 : sec0 y (consB true (fun i => I i.succ)) (consN (a' + 1) (fun i => α i.succ)) = 0 :=
          sec0_consB_true y _ _ _
        have hz2 : sec0 y (consB true (fun i => I i.succ)) (consN (a' + 1 - 1) (fun i => α i.succ)) = 0 :=
          sec0_consB_true y _ _ _
        rw [hz1, hz2, CM.act_zero, if_neg (Nat.succ_ne_zero a'), sub_self, zero_add]
        have hfn : (fun J' β' => sec0 y (consB false J') (consN (a' + 1) β')) =
            fun _ _ => (0 : M) := by
          funext J' β'; exact sec0_consB_false_succ y J' a' β'
        rw [hfn]
        unfold kosDiffAll
        have hz : sumFin n (fun k =>
            if (fun i => I i.succ) k then (0 : M)
            else kosSign (fun i => I i.succ) k •
              ((tailCM CM).act 0 k - (if (fun i => α i.succ) k = 0 then 0 else 0))) =
            sumFin n (fun _ => (0 : M)) := by
          apply sumFin_congr
          intro k
          by_cases hk : I k.succ = true
          · simp [hk]
          · have hkf : I k.succ = false := Bool.eq_false_iff.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceIte, (tailCM CM).act_zero]
            by_cases hak : α k.succ = 0 <;> simp [hak, zsmul_zero]
        exact (hz.trans (sumFin_zero_fn n))
  · rw [kosDiffAll_consB_true, sec0_consB_true]
    have hfn : (fun J' β' => sec0 y (consB true J') (consN (α ⟨0, Nat.zero_lt_succ n⟩) β')) =
        fun _ _ => (0 : M) := by
      funext J' β'; exact sec0_consB_true y J' _ β'
    rw [hfn]
    unfold kosDiffAll
    have hz : sumFin n (fun k =>
        if (fun i => I i.succ) k then (0 : M)
        else kosSign (fun i => I i.succ) k •
          ((tailCM CM).act 0 k - (if (fun i => α i.succ) k = 0 then 0 else 0))) =
        sumFin n (fun _ => (0 : M)) := by
      apply sumFin_congr
      intro k
      by_cases hk : I k.succ = true
      · simp [hk]
      · have hkf : I k.succ = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceIte, (tailCM CM).act_zero]
        by_cases hak : α k.succ = 0 <;> simp [hak, zsmul_zero]
    rw [hz, sumFin_zero_fn, neg_zero]

lemma hom0_consB_true {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M)
    (B : Nat) (c : KosChain (n + 1) M) (I' : Fin n → Bool) (a : Nat) (α' : Fin n → Nat) :
    hom0 CM B c (consB true I') (consN a α') =
      -sumFin (B - a) (fun j =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (c (consB false I') (consN (a + 1 + j.val) α'))) := by
  simp [hom0, consB_head, consN_head]
  rfl

lemma hom0_consB_false {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M)
    (B : Nat) (c : KosChain (n + 1) M) (I' : Fin n → Bool) (a : Nat) (α' : Fin n → Nat) :
    hom0 CM B c (consB false I') (consN a α') = 0 := by
  change (if consB false I' ⟨0, Nat.zero_lt_succ n⟩ then _ else 0) = 0
  rw [consB_head]
  rfl

lemma hom0_homotopy {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod (n + 1) M)
    (B : Nat) (c : KosChain (n + 1) M) (hc : HasBound c B)
    (I : Fin (n + 1) → Bool) (α : Fin (n + 1) → Nat) :
    kosDiffAll CM (hom0 CM B c) I α + hom0 CM B (kosDiffAll CM c) I α =
      c I α - sec0 (eps0 CM B c) I α := by
  obtain ⟨b, I', rfl⟩ : ∃ b I', I = consB b I' :=
    ⟨I ⟨0, Nat.zero_lt_succ n⟩, fun i => I i.succ, (consB_eta I).symm⟩
  obtain ⟨a, α', rfl⟩ : ∃ a α', α = consN a α' :=
    ⟨α ⟨0, Nat.zero_lt_succ n⟩, fun i => α i.succ, (consN_eta α).symm⟩
  cases b
  · have h_hom_d : hom0 CM B (kosDiffAll CM c) (consB false I') (consN a α') = 0 :=
      hom0_consB_false CM B (kosDiffAll CM c) I' a α'
    have h_d_hom : kosDiffAll CM (hom0 CM B c) (consB false I') (consN a α') =
        CM.act (hom0 CM B c (consB true I') (consN a α')) ⟨0, Nat.zero_lt_succ n⟩ -
          (if a = 0 then 0 else hom0 CM B c (consB true I') (consN (a - 1) α')) := by
      rw [kosDiffAll_consB_false]
      have hfn : (fun J' β' => hom0 CM B c (consB false J') (consN a β')) =
          fun _ _ => (0 : M) := by
        funext J' β'; exact hom0_consB_false CM B c J' a β'
      rw [hfn]
      unfold kosDiffAll
      have hz : sumFin n (fun k =>
          if I' k then (0 : M)
          else kosSign I' k • ((tailCM CM).act 0 k - (if α' k = 0 then 0 else 0))) =
          sumFin n (fun _ => (0 : M)) := by
        apply sumFin_congr
        intro k
        by_cases hk : I' k = true
        · simp [hk]
        · have hkf : I' k = false := Bool.eq_false_iff.mpr hk
          simp only [hkf, Bool.false_eq_true, ↓reduceIte, (tailCM CM).act_zero]
          by_cases hak : α' k = 0 <;> simp [hak, zsmul_zero]
      rw [hz, sumFin_zero_fn, add_zero]
    have h_act_hom : CM.act (hom0 CM B c (consB true I') (consN a α')) ⟨0, Nat.zero_lt_succ n⟩ =
        -sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
            (c (consB false I') (consN (a + 1 + j.val) α'))) := by
      rw [hom0_consB_true]
      rw [add_map_neg (fun x => CM.act x ⟨0, Nat.zero_lt_succ n⟩)
        (fun x y => CM.act_add x y ⟨0, Nat.zero_lt_succ n⟩)]
      rw [sumFin_map (fun x => CM.act x ⟨0, Nat.zero_lt_succ n⟩)
        (fun x y => CM.act_add x y ⟨0, Nat.zero_lt_succ n⟩)]
      rfl
    rw [h_d_hom, h_hom_d, add_zero, h_act_hom]
    cases a with
    | zero =>
        simp only [↓reduceIte, Nat.sub_zero, zero_add, sub_zero]
        rw [sec0_consB_false_zero]
        unfold eps0
        change -sumFin B (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
            (c (consB false I') (consN (1 + j.val) α'))) =
          c (consB false I') (consN 0 α') -
            (iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ 0 (c (consB false I') (consN 0 α')) +
              sumFin B (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
                (c (consB false I') (consN (j.val + 1) α'))))
        have hsum : sumFin B (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
            (c (consB false I') (consN (1 + j.val) α'))) =
            sumFin B (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
              (c (consB false I') (consN (j.val + 1) α'))) := by
          apply sumFin_congr; intro j; rw [Nat.add_comm 1 j.val]
        rw [hsum]
        change -_ = c (consB false I') (consN 0 α') - (c (consB false I') (consN 0 α') + _)
        abel
    | succ a' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          hom0_consB_true]
        rw [sec0_consB_false_succ, sub_zero]
        by_cases hle : a' + 1 ≤ B
        · have hsub : B - a' = (B - (a' + 1)) + 1 := by omega
          rw [hsub]
          change -sumFin (B - (a' + 1)) (fun j =>
              iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
                (c (consB false I') (consN (a' + 1 + 1 + j.val) α'))) -
            -(iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ 0
                (c (consB false I') (consN (a' + 1 + 0) α')) +
              sumFin (B - (a' + 1)) (fun j =>
                iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
                  (c (consB false I') (consN (a' + 1 + (j.val + 1)) α')))) =
            c (consB false I') (consN (a' + 1) α')
          have hsum : sumFin (B - (a' + 1)) (fun j =>
              iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
                (c (consB false I') (consN (a' + 1 + (j.val + 1)) α'))) =
              sumFin (B - (a' + 1)) (fun j =>
                iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ (j.val + 1)
                  (c (consB false I') (consN (a' + 1 + 1 + j.val) α'))) := by
            apply sumFin_congr
            intro j
            have heq : a' + 1 + (j.val + 1) = a' + 1 + 1 + j.val := by omega
            rw [heq]
          rw [hsum]
          change -_ - -(c (consB false I') (consN (a' + 1) α') + _) = _
          abel
        · have h1 : B - (a' + 1) = 0 := by omega
          have h2 : B - a' = 0 := by omega
          have hc0 : c (consB false I') (consN (a' + 1) α') = 0 :=
            hc (consB false I') (consN (a' + 1) α')
              ⟨⟨0, Nat.zero_lt_succ n⟩, by rw [consN_head]; omega⟩
          rw [h1, h2, hc0]
          simp [sumFin]
  · rw [sec0_consB_true, sub_zero, kosDiffAll_consB_true, hom0_consB_true]
    have h_d_hom : -kosDiffAll (tailCM CM) (fun J' β' => hom0 CM B c (consB true J') (consN a β')) I' α' =
        sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN (a + 1 + j.val) β')) I' α')) := by
      have hfn : (fun J' β' => hom0 CM B c (consB true J') (consN a β')) =
          fun J' β' => -sumFin (B - a) (fun j =>
            iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
              (c (consB false J') (consN (a + 1 + j.val) β'))) := by
        funext J' β'; exact hom0_consB_true CM B c J' a β'
      rw [hfn]
      rw [kosDiffAll_map (tailCM CM) _ (fun x => -x)
        (fun x y => neg_add x y) (fun x k => (add_map_neg (fun y => (tailCM CM).act y k)
          (fun y z => (tailCM CM).act_add y z k) x).symm)]
      rw [neg_neg, kosDiffAll_sumFin]
      apply sumFin_congr
      intro j
      exact kosDiffAll_map (tailCM CM) _
        (iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val)
        (iterateAct_add CM ⟨0, Nat.zero_lt_succ n⟩ j.val)
        (fun x k => iterateAct_comm CM ⟨0, Nat.zero_lt_succ n⟩ k.succ j.val x) I' α'
    have h_hom_d : -sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (kosDiffAll CM c (consB false I') (consN (a + 1 + j.val) α'))) =
        -sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩ -
              c (consB true I') (consN (a + j.val) α'))) -
        sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN (a + 1 + j.val) β')) I' α')) := by
      have hsub : sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (kosDiffAll CM c (consB false I') (consN (a + 1 + j.val) α'))) =
          sumFin (B - a) (fun j =>
            iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
              (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩ -
                c (consB true I') (consN (a + j.val) α'))) +
          sumFin (B - a) (fun j =>
            iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
              (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN (a + 1 + j.val) β')) I' α')) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro j
        rw [kosDiffAll_consB_false, iterateAct_add]
        have hne : a + 1 + j.val ≠ 0 := by omega
        have hdec : a + 1 + j.val - 1 = a + j.val := by omega
        simp only [hne, ↓reduceIte, hdec]
      rw [hsub]
      abel
    rw [h_d_hom, h_hom_d]
    have htel : -sumFin (B - a) (fun j =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩ -
            c (consB true I') (consN (a + j.val) α'))) = c (consB true I') (consN a α') := by
      let g : Nat → M := fun t =>
        iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ t (c (consB true I') (consN (a + t) α'))
      have hmatch : sumFin (B - a) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩ -
              c (consB true I') (consN (a + j.val) α'))) =
          sumFin (B - a) (fun j => g (j.val + 1) - g j.val) := by
        apply sumFin_congr
        intro j
        rw [iterateAct_sub]
        have h1 : iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩) =
            g (j.val + 1) := by
          have hae : a + (j.val + 1) = a + 1 + j.val := by omega
          simp only [g, hae]
          rw [iterateAct_comm]
          rfl
        have h2 : iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (c (consB true I') (consN (a + j.val) α')) = g j.val := rfl
        rw [h1, h2]
      rw [hmatch, sumFin_telescope]
      by_cases hle : B ≤ a
      · have h0 : B - a = 0 := by omega
        have hc0 : c (consB true I') (consN a α') = 0 :=
          hc (consB true I') (consN a α') ⟨⟨0, Nat.zero_lt_succ n⟩, by rw [consN_head]; exact hle⟩
        rw [h0, sub_self, neg_zero, hc0]
      · have hB : a + (B - a) = B := by omega
        have hcB : c (consB true I') (consN (a + (B - a)) α') = 0 := by
          rw [hB]
          exact hc (consB true I') (consN B α') ⟨⟨0, Nat.zero_lt_succ n⟩, by rw [consN_head]⟩
        have hgB : g (B - a) = 0 := by
          simp only [g, hcB, iterateAct_zero]
        rw [hgB, zero_sub, neg_neg]
        rfl
    calc
      sumFin (B - a) (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN (a + 1 + j.val) β')) I' α')) +
        (-sumFin (B - a) (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩ -
            c (consB true I') (consN (a + j.val) α'))) -
        sumFin (B - a) (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
          (kosDiffAll (tailCM CM) (fun J' β' => c (consB false J') (consN (a + 1 + j.val) β')) I' α')))
        = -sumFin (B - a) (fun j => iterateAct CM ⟨0, Nat.zero_lt_succ n⟩ j.val
            (CM.act (c (consB true I') (consN (a + 1 + j.val) α')) ⟨0, Nat.zero_lt_succ n⟩ -
              c (consB true I') (consN (a + j.val) α'))) := by abel
      _ = c (consB true I') (consN a α') := htel

def epsAll (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    CommDerivMod n M → KosChain n M → M
  | 0, _, _, _, c => c (fun _ => false) (fun _ => 0)
  | _ + 1, _, _, CM, c => epsAll B (tailCM CM) (eps0 CM B c)

def secAll : {n : Nat} → {M : Type} → [AddCommGroup M] → M → KosChain n M
  | 0, _, _, m => fun _ _ => m
  | n + 1, _, _, m => sec0 (secAll (n := n) m)

def homAll (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    CommDerivMod n M → KosChain n M → KosChain n M
  | 0, _, _, _, _ => fun _ _ => 0
  | _ + 1, _, _, CM, c =>
      fun I α => hom0 CM B c I α + sec0 (homAll B (tailCM CM) (eps0 CM B c)) I α

lemma secAll_zero : {n : Nat} → {M : Type} → [AddCommGroup M] →
    secAll (n := n) (0 : M) = fun _ _ => 0
  | 0, _, _ => rfl
  | n + 1, M, _ => by
      change sec0 (secAll (n := n) (0 : M)) = fun _ _ => 0
      rw [secAll_zero (n := n), sec0_zero_fn]

lemma homAll_zero_fn (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    (CM : CommDerivMod n M) → homAll B CM (fun _ _ => 0) = fun _ _ => 0
  | 0, _, _, _ => rfl
  | _ + 1, _, _, CM => by
      funext I α
      change hom0 CM B (fun _ _ => 0) I α +
        sec0 (homAll B (tailCM CM) (eps0 CM B (fun _ _ => 0))) I α = 0
      rw [hom0_zero_fn, eps0_zero_fn, homAll_zero_fn B (tailCM CM), sec0_zero_fn, add_zero]

lemma epsAll_secAll (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    (CM : CommDerivMod n M) → (m : M) → epsAll B CM (secAll m) = m
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, CM, m => by
      change epsAll B (tailCM CM) (eps0 CM B (sec0 (secAll m))) = m
      rw [eps0_sec0, epsAll_secAll B (tailCM CM) m]

lemma epsAll_kosDiffAll (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    (CM : CommDerivMod n M) → (c : KosChain n M) → HasBound c B →
    epsAll B CM (kosDiffAll CM c) = 0
  | 0, _, _, CM, c, _ => by
      change kosDiffAll CM c (fun _ => false) (fun _ => 0) = 0
      rfl
  | _ + 1, _, _, CM, c, hc => by
      change epsAll B (tailCM CM) (eps0 CM B (kosDiffAll CM c)) = 0
      rw [eps0_kosDiffAll CM B c hc]
      exact epsAll_kosDiffAll B (tailCM CM) (eps0 CM B c) (eps0_hasBound CM B c hc)

lemma homAll_homotopy (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    (CM : CommDerivMod n M) → (c : KosChain n M) → HasBound c B →
    ∀ I α, kosDiffAll CM (homAll B CM c) I α + homAll B CM (kosDiffAll CM c) I α =
      c I α - secAll (epsAll B CM c) I α
  | 0, _, _, CM, c, _, I, α => by
      have hI : I = fun _ => false := funext (fun i => Fin.elim0 i)
      have hα : α = fun _ => 0 := funext (fun i => Fin.elim0 i)
      change kosDiffAll CM (fun _ _ => 0) I α + 0 =
        c I α - c (fun _ => false) (fun _ => 0)
      have h0 : kosDiffAll CM (fun _ _ => 0) I α = 0 := rfl
      rw [h0, add_zero, hI, hα, sub_self]
  | _ + 1, _, _, CM, c, hc, I, α => by
      have hsum : homAll B CM c =
          fun I' α' => hom0 CM B c I' α' + sec0 (homAll B (tailCM CM) (eps0 CM B c)) I' α' := rfl
      have hdiff_add : ∀ (x y : KosChain _ _),
          kosDiffAll CM (fun I' α' => x I' α' + y I' α') I α =
            kosDiffAll CM x I α + kosDiffAll CM y I α := by
        intro x y
        unfold kosDiffAll
        rw [← sumFin_add]
        apply sumFin_congr
        intro k
        by_cases hIk : I k = true
        · simp [hIk]
        · have hIkf : I k = false := Bool.eq_false_iff.mpr hIk
          simp only [hIkf, Bool.false_eq_true, ↓reduceIte]
          rw [← zsmul_add]
          congr 1
          rw [CM.act_add]
          by_cases hak : α k = 0
          · simp [hak]
          · simp [hak]; abel
      rw [hsum, hdiff_add, kosDiffAll_sec0]
      change (kosDiffAll CM (hom0 CM B c) I α +
          sec0 (kosDiffAll (tailCM CM) (homAll B (tailCM CM) (eps0 CM B c))) I α) +
        (hom0 CM B (kosDiffAll CM c) I α +
          sec0 (homAll B (tailCM CM) (eps0 CM B (kosDiffAll CM c))) I α) =
        c I α - sec0 (secAll (epsAll B (tailCM CM) (eps0 CM B c))) I α
      rw [eps0_kosDiffAll CM B c hc]
      have h0 := hom0_homotopy CM B c hc I α
      have h1 : sec0 (kosDiffAll (tailCM CM) (homAll B (tailCM CM) (eps0 CM B c))) I α +
          sec0 (homAll B (tailCM CM) (kosDiffAll (tailCM CM) (eps0 CM B c))) I α =
          sec0 (eps0 CM B c) I α - sec0 (secAll (epsAll B (tailCM CM) (eps0 CM B c))) I α := by
        by_cases hIb : I 0 = false <;> by_cases ha : α 0 = 0
        · have hsec : (!(I ⟨0, Nat.zero_lt_succ _⟩) && decide (α ⟨0, Nat.zero_lt_succ _⟩ = 0)) = true := by
            change (!(I 0) && decide (α 0 = 0)) = true
            simp [hIb, ha]
          simp only [sec0, hsec, ↓reduceIte]
          exact homAll_homotopy B (tailCM CM) (eps0 CM B c) (eps0_hasBound CM B c hc)
            (fun i => I i.succ) (fun i => α i.succ)
        · have hsec : (!(I ⟨0, Nat.zero_lt_succ _⟩) && decide (α ⟨0, Nat.zero_lt_succ _⟩ = 0)) = false := by
            change (!(I 0) && decide (α 0 = 0)) = false
            simp [hIb, ha]
          simp only [sec0, hsec, Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero]
        · have hsec : (!(I ⟨0, Nat.zero_lt_succ _⟩) && decide (α ⟨0, Nat.zero_lt_succ _⟩ = 0)) = false := by
            change (!(I 0) && decide (α 0 = 0)) = false
            simp [hIb, ha]
          simp only [sec0, hsec, Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero]
        · have hsec : (!(I ⟨0, Nat.zero_lt_succ _⟩) && decide (α ⟨0, Nat.zero_lt_succ _⟩ = 0)) = false := by
            change (!(I 0) && decide (α 0 = 0)) = false
            simp [hIb, ha]
          simp only [sec0, hsec, Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero]
      calc
        (kosDiffAll CM (hom0 CM B c) I α +
            sec0 (kosDiffAll (tailCM CM) (homAll B (tailCM CM) (eps0 CM B c))) I α) +
          (hom0 CM B (kosDiffAll CM c) I α +
            sec0 (homAll B (tailCM CM) (kosDiffAll (tailCM CM) (eps0 CM B c))) I α)
          = (kosDiffAll CM (hom0 CM B c) I α + hom0 CM B (kosDiffAll CM c) I α) +
            (sec0 (kosDiffAll (tailCM CM) (homAll B (tailCM CM) (eps0 CM B c))) I α +
              sec0 (homAll B (tailCM CM) (kosDiffAll (tailCM CM) (eps0 CM B c))) I α) := by abel
        _ = (c I α - sec0 (eps0 CM B c) I α) +
            (sec0 (eps0 CM B c) I α - sec0 (secAll (epsAll B (tailCM CM) (eps0 CM B c))) I α) := by
            rw [h0, h1]
        _ = c I α - sec0 (secAll (epsAll B (tailCM CM) (eps0 CM B c))) I α := by abel

lemma epsAll_inDegree_succ (B : Nat) : {n : Nat} → {M : Type} → [AddCommGroup M] →
    (CM : CommDerivMod n M) → (c : KosChain n M) → (p : Nat) →
    InDegree c (p + 1) → epsAll B CM c = 0
  | 0, _, _, _, c, p, hc => by
      apply hc (fun _ => false) (fun _ => 0)
      change (0 : Nat) ≠ p + 1
      omega
  | _ + 1, M, _, CM, c, p, hc => by
      change epsAll B (tailCM CM) (eps0 CM B c) = 0
      apply epsAll_inDegree_succ B (tailCM CM) (eps0 CM B c) p
      intro I' α' hpop
      unfold eps0
      have hz : sumFin (B + 1) (fun j =>
          iterateAct CM ⟨0, Nat.zero_lt_succ _⟩ j.val (c (consB false I') (consN j.val α'))) =
          sumFin (B + 1) (fun _ => (0 : M)) := by
        apply sumFin_congr
        intro j
        have hne : popcount (consB false I') ≠ p + 1 := by
          rw [popcount_consB_false]; exact hpop
        rw [hc (consB false I') (consN j.val α') hne, iterateAct_zero]
      rw [hz, sumFin_zero_fn]

lemma part4 : Part4 := by
  intro n M _ CM B
  refine ⟨epsAll B CM, secAll, homAll B CM, ?_, ?_, ?_, ?_⟩
  · intro m; exact epsAll_secAll B CM m
  · intro c hc; exact epsAll_kosDiffAll B CM c hc
  · intro c hc I α; exact homAll_homotopy B CM c hc I α
  · intro c p hc hdeg hcyc
    refine ⟨homAll B CM c, ?_⟩
    intro I α
    have h := homAll_homotopy B CM c hc I α
    have hcyc' : kosDiffAll CM c = fun _ _ => 0 := funext (fun I' => funext (fun α' => hcyc I' α'))
    have heps : epsAll B CM c = 0 := epsAll_inDegree_succ B CM c p hdeg
    rw [hcyc', homAll_zero_fn, heps, secAll_zero, add_zero, sub_zero] at h
    exact h

end Part4Proof

end OMA.P_mo_412058

theorem OMA.solution : type_of% @OMA.S_mo_412058.main :=
  ⟨OMA.P_mo_412058.part1, OMA.P_mo_412058.part2, OMA.P_mo_412058.part3, OMA.P_mo_412058.part4⟩
