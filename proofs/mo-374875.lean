import OMAStatements.S_mo_374875

/-!
# Proof of Generators and Relations for `D(P(V), O(n))` (mo-374875)

Zero extra imports beyond `OMAStatements.S_mo_374875`.
-/

namespace OMA.S_mo_374875

/-! ## Part 1: Concrete Polynomial Differential Operators `x_i ∂_j` -/

private theorem incAt_decAt_self {r : Nat} (α : Fin r → Nat) (i : Fin r) (hi : α i ≠ 0) :
    incAt (decAt α i) i = α := by
  funext p
  unfold incAt decAt
  if hp : p = i then
    subst hp
    simp only [ite_true]
    omega
  else
    simp only [if_neg hp]

private theorem decAt_incAt_self {r : Nat} (α : Fin r → Nat) (i : Fin r) :
    decAt (incAt α i) i = α := by
  funext p
  unfold incAt decAt
  if hp : p = i then
    subst hp
    simp only [ite_true]
    omega
  else
    simp only [if_neg hp]

private theorem decAt_comm {r : Nat} (α : Fin r → Nat) (a c : Fin r) :
    decAt (decAt α a) c = decAt (decAt α c) a := by
  funext p
  unfold decAt
  if hpa : p = a then
    if hpc : p = c then
      simp only [if_pos hpa, if_pos hpc]
    else
      simp only [if_pos hpa, if_neg hpc]
  else
    if hpc : p = c then
      simp only [if_neg hpa, if_pos hpc]
    else
      simp only [if_neg hpa, if_neg hpc]

private theorem incAt_comm {r : Nat} (α : Fin r → Nat) (b d : Fin r) :
    incAt (incAt α b) d = incAt (incAt α d) b := by
  funext p
  unfold incAt
  if hpb : p = b then
    if hpd : p = d then
      simp only [if_pos hpb, if_pos hpd]
    else
      simp only [if_pos hpb, if_neg hpd]
  else
    if hpd : p = d then
      simp only [if_neg hpb, if_pos hpd]
    else
      simp only [if_neg hpb, if_neg hpd]

private theorem decAt_incAt_comm {r : Nat} (α : Fin r → Nat) {b c : Fin r} (hbc : b ≠ c) :
    decAt (incAt α b) c = incAt (decAt α c) b := by
  funext p
  unfold incAt decAt
  if hpb : p = b then
    have hpc : p ≠ c := by rw [hpb]; exact hbc
    simp only [if_pos hpb, if_neg hpc]
  else
    if hpc : p = c then
      simp only [if_neg hpb, if_pos hpc]
    else
      simp only [if_neg hpb, if_neg hpc]

private theorem finNatSum_incAt : ∀ (r : Nat) (α : Fin r → Nat) (j : Fin r),
    finNatSum r (incAt α j) = finNatSum r α + 1
  | 0, _, j => Fin.elim0 j
  | r + 1, α, j => by
      simp only [finNatSum]
      if hj : j.1 < r then
        have hlast : incAt α j ⟨r, Nat.lt_succ_self r⟩ = α ⟨r, Nat.lt_succ_self r⟩ := by
          unfold incAt
          have hne : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne]
        have hfun : (fun i : Fin r => incAt α j ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            incAt (fun i : Fin r => α ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, hj⟩ := by
          funext i
          unfold incAt
          have hiff : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 1)) = j ↔ i = ⟨j.1, hj⟩ := by
            cases i; cases j; simp only [Fin.mk.injEq]
          if heq : i = ⟨j.1, hj⟩ then
            rw [if_pos (hiff.mpr heq), if_pos heq]
          else
            rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
        rw [hlast, hfun, finNatSum_incAt r]
        omega
      else
        have hjeq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
        subst hjeq
        have hlast : incAt α ⟨r, Nat.lt_succ_self r⟩ ⟨r, Nat.lt_succ_self r⟩ =
            α ⟨r, Nat.lt_succ_self r⟩ + 1 := by
          unfold incAt; simp only [ite_true]
        have hfun : (fun i : Fin r => incAt α ⟨r, Nat.lt_succ_self r⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            (fun i : Fin r => α ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
          funext i
          unfold incAt
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne]
        rw [hlast, hfun]
        omega

private theorem finNatSum_decAt {r : Nat} (α : Fin r → Nat) (i : Fin r) (hi : α i ≠ 0) :
    finNatSum r (decAt α i) + 1 = finNatSum r α := by
  have h := finNatSum_incAt r (decAt α i) i
  rw [incAt_decAt_self α i hi] at h
  exact h.symm

private theorem finNatSum_inc_dec {r : Nat} (α : Fin r → Nat) (i j : Fin r) (hi : α i ≠ 0) :
    finNatSum r (incAt (decAt α i) j) = finNatSum r α := by
  rw [finNatSum_incAt, finNatSum_decAt α i hi]

private theorem eulerOp_diag {r : Nat} (p : Fin r) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    eulerOp p p f α = (α p : Int) * f α := by
  unfold eulerOp
  if hp : α p = 0 then
    rw [if_pos hp, hp]
    simp
  else
    rw [if_neg hp, incAt_decAt_self α p hp]
    unfold decAt
    simp only [ite_true]
    have hnat : α p - 1 + 1 = α p := by omega
    rw [hnat]

private theorem eulerOp_sum_diag (r : Nat) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    finIntSum r (fun p => eulerOp p p f α) = (finNatSum r α : Int) * f α := by
  have hfun : (fun p : Fin r => eulerOp p p f α) = (fun p : Fin r => (α p : Int) * f α) := by
    funext p
    exact eulerOp_diag p f α
  rw [hfun]
  clear hfun
  suffices ∀ (k : Nat) (g : Fin k → Nat) (c : Int),
      finIntSum k (fun p => (g p : Int) * c) = (finNatSum k g : Int) * c from
    this r α (f α)
  intro k
  induction k with
  | zero => intro _ _; simp [finIntSum, finNatSum]
  | succ k ih =>
      intro g c
      simp only [finIntSum, finNatSum]
      rw [ih]
      push_cast
      ring

private theorem eulerOp_homog (r n : Nat) (i j : Fin r) (f : (Fin r → Nat) → Int)
    (hf : IsHomogDeg r n f) : IsHomogDeg r n (eulerOp i j f) := by
  intro α hα
  unfold eulerOp
  if hi : α i = 0 then
    rw [if_pos hi]
  else
    rw [if_neg hi]
    have hdeg : finNatSum r (incAt (decAt α i) j) ≠ n := by
      rw [finNatSum_inc_dec α i j hi]
      exact hα
    rw [hf _ hdeg]
    ring

/-! ### Normal-Ordered Second-Order Weyl Operator `x_a x_c ∂_b ∂_d` -/

private def weyl2 {r : Nat} (a c b d : Fin r) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) : Int :=
  if α a = 0 then 0
  else if (decAt α a) c = 0 then 0
  else
    let β := decAt (decAt α a) c
    ((β b + 1 : Nat) : Int) * (((incAt β b) d + 1 : Nat) : Int) * f (incAt (incAt β b) d)

private theorem weyl2_swap_left {r : Nat} (a c b d : Fin r)
    (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    weyl2 a c b d f α = weyl2 c a b d f α := by
  unfold weyl2
  if hac : a = c then
    subst hac; rfl
  else
    have hca : c ≠ a := fun h => hac h.symm
    have h1 : (decAt α a) c = α c := by unfold decAt; rw [if_neg hca]
    have h2 : (decAt α c) a = α a := by unfold decAt; rw [if_neg hac]
    rw [h1, h2]
    if ha : α a = 0 then
      rw [if_pos ha]
      if hc : α c = 0 then rw [if_pos hc]
      else rw [if_neg hc, if_pos ha]
    else if hc : α c = 0 then
      rw [if_neg ha, if_pos hc, if_pos hc]
    else
      rw [if_neg ha, if_neg hc, if_neg hc, if_neg ha, decAt_comm α a c]

private theorem weyl2_swap_right {r : Nat} (a c b d : Fin r)
    (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    weyl2 a c b d f α = weyl2 a c d b f α := by
  unfold weyl2
  if ha : α a = 0 then
    rw [if_pos ha, if_pos ha]
  else if hc : (decAt α a) c = 0 then
    rw [if_neg ha, if_pos hc, if_neg ha, if_pos hc]
  else
    rw [if_neg ha, if_neg hc, if_neg ha, if_neg hc]
    dsimp only
    rw [incAt_comm _ b d]
    if hbd : b = d then
      subst hbd; rfl
    else
      have hdb : d ≠ b := fun h => hbd h.symm
      have h1 : incAt (decAt (decAt α a) c) b d = (decAt (decAt α a) c) d := by
        unfold incAt; rw [if_neg hdb]
      have h2 : incAt (decAt (decAt α a) c) d b = (decAt (decAt α a) c) b := by
        unfold incAt; rw [if_neg hbd]
      rw [h1, h2]
      ring

private theorem eulerOp_comp_eq_weyl2 {r : Nat} (a b c d : Fin r)
    (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    eulerOp a b (eulerOp c d f) α =
      weyl2 a c b d f α + (if b = c then eulerOp a d f α else 0) := by
  unfold eulerOp weyl2
  if ha : α a = 0 then
    rw [if_pos ha, if_pos ha]
    if hbc : b = c then rw [if_pos hbc, if_pos ha]; ring
    else rw [if_neg hbc]; ring
  else
    rw [if_neg ha, if_neg ha]
    if hbc : b = c then
      subst hbc
      rw [if_pos rfl, if_neg ha]
      have hinc_pos : incAt (decAt α a) b b ≠ 0 := by
        unfold incAt; simp only [ite_true]; omega
      rw [if_neg hinc_pos, decAt_incAt_self]
      if hcb : (decAt α a) b = 0 then
        rw [if_pos hcb, hcb]
        push_cast
        ring
      else
        rw [if_neg hcb]
        dsimp only
        have hinc_dec : incAt (decAt (decAt α a) b) b = decAt α a :=
          incAt_decAt_self (decAt α a) b hcb
        rw [hinc_dec]
        have hadd : (decAt (decAt α a) b) b + 1 = (decAt α a) b := by
          change (if b = b then (decAt α a) b - 1 else (decAt α a) b) + 1 = (decAt α a) b
          simp only [ite_true]
          omega
        rw [hadd]
        push_cast
        ring
    else
      rw [if_neg hbc]
      have hcb : c ≠ b := fun h => hbc h.symm
      have hinc_eq : incAt (decAt α a) b c = (decAt α a) c := by
        unfold incAt; rw [if_neg hcb]
      rw [hinc_eq]
      if hc0 : (decAt α a) c = 0 then
        rw [if_pos hc0, if_pos hc0]
        ring
      else
        rw [if_neg hc0, if_neg hc0]
        dsimp only
        rw [decAt_incAt_comm (decAt α a) hbc]
        have hdec_eq : (decAt (decAt α a) c) b = (decAt α a) b := by
          unfold decAt; rw [if_neg hbc]
        rw [hdec_eq]
        ring

private theorem eulerOp_gl_bracket (r : Nat) (a b c d : Fin r)
    (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    eulerOp a b (eulerOp c d f) α - eulerOp c d (eulerOp a b f) α =
      (if b = c then eulerOp a d f α else 0) - (if a = d then eulerOp c b f α else 0) := by
  rw [eulerOp_comp_eq_weyl2 a b c d, eulerOp_comp_eq_weyl2 c d a b]
  rw [weyl2_swap_left a c b d, weyl2_swap_right c a b d]
  have hiff : (d = a) ↔ (a = d) := eq_comm
  if had : a = d then
    rw [if_pos had, if_pos (hiff.mpr had)]; ring
  else
    rw [if_neg had, if_neg (fun h => had (hiff.mp h))]; ring

private theorem eulerOp_quantized_minor (r : Nat) (i j k l : Fin r)
    (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    eulerOp k i (eulerOp l j f) α - eulerOp l i (eulerOp k j f) α -
      (if i = l then eulerOp k j f α else 0) + (if i = k then eulerOp l j f α else 0) = 0 := by
  rw [eulerOp_comp_eq_weyl2 k i l j, eulerOp_comp_eq_weyl2 l i k j]
  rw [weyl2_swap_left k l i j]
  ring

private theorem part1_proof : Part1 :=
  ⟨eulerOp_gl_bracket, eulerOp_quantized_minor, eulerOp_sum_diag, eulerOp_homog⟩

/-! ## Part 2 & Part 3: Associative Ring Helpers and Casimir Identities -/

private theorem r_add_zero (A : AssocRing) (a : A.R) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem r_neg_add (A : AssocRing) (a : A.R) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem r_add_cancel_right (A : AssocRing) {a b c : A.R}
    (h : A.add a c = A.add b c) : a = b := by
  have h1 := congrArg (fun x => A.add x (A.neg c)) h
  rw [A.add_assoc, A.add_assoc, A.add_neg, r_add_zero, r_add_zero] at h1
  exact h1

private theorem r_mul_zero (A : AssocRing) (a : A.R) : A.mul a A.zero = A.zero := by
  apply r_add_cancel_right A (c := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, A.zero_add]

private theorem r_zero_mul (A : AssocRing) (a : A.R) : A.mul A.zero a = A.zero := by
  apply r_add_cancel_right A (c := A.mul A.zero a)
  rw [← A.right_distrib, A.zero_add, A.zero_add]

private theorem r_neg_unique (A : AssocRing) {a b : A.R} (h : A.add a b = A.zero) :
    b = A.neg a := by
  apply r_add_cancel_right A (c := a)
  rw [A.add_comm b a, h, r_neg_add]

private theorem r_neg_neg (A : AssocRing) (a : A.R) : A.neg (A.neg a) = a :=
  (r_neg_unique A (r_neg_add A a)).symm

private theorem r_neg_zero (A : AssocRing) : A.neg A.zero = A.zero :=
  (r_neg_unique A (A.zero_add A.zero)).symm

private theorem r_neg_add_distrib (A : AssocRing) (a b : A.R) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply (r_neg_unique A ?_).symm
  rw [A.add_assoc, ← A.add_assoc b (A.neg a), A.add_comm b (A.neg a),
    A.add_assoc (A.neg a) b, A.add_neg, r_add_zero, A.add_neg]

private theorem r_mul_neg (A : AssocRing) (a b : A.R) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply r_neg_unique A
  rw [← A.left_distrib, A.add_neg, r_mul_zero]

private theorem r_neg_mul (A : AssocRing) (a b : A.R) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply r_neg_unique A
  rw [← A.right_distrib, A.add_neg, r_zero_mul]

private theorem r_sub_eq_add_neg (A : AssocRing) (a b c : A.R)
    (h : rSub A a b = c) : a = A.add b c := by
  unfold rSub at h
  rw [← h, A.add_comm b, A.add_assoc, r_neg_add, r_add_zero]

private theorem r_add_left_comm (A : AssocRing) (a b c : A.R) :
    A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

private theorem rNatMul_zero (A : AssocRing) (n : Nat) : rNatMul A n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rNatMul, ih, A.zero_add]

private theorem rNatMul_add (A : AssocRing) (m n : Nat) (x : A.R) :
    rNatMul A (m + n) x = A.add (rNatMul A m x) (rNatMul A n x) := by
  induction n with
  | zero => simp only [Nat.add_zero, rNatMul, r_add_zero]
  | succ n ih =>
      change rNatMul A ((m + n) + 1) x = A.add (rNatMul A m x) (A.add (rNatMul A n x) x)
      simp only [rNatMul]
      rw [ih, A.add_assoc]

private theorem rNatMul_distrib (A : AssocRing) (n : Nat) (x y : A.R) :
    rNatMul A n (A.add x y) = A.add (rNatMul A n x) (rNatMul A n y) := by
  induction n with
  | zero => simp only [rNatMul, A.zero_add]
  | succ n ih =>
      simp only [rNatMul]
      rw [ih, A.add_assoc, ← A.add_assoc (rNatMul A n y) x, A.add_comm (rNatMul A n y) x,
        A.add_assoc x, ← A.add_assoc]

private theorem rNatMul_neg (A : AssocRing) (n : Nat) (x : A.R) :
    rNatMul A n (A.neg x) = A.neg (rNatMul A n x) := by
  induction n with
  | zero => simp only [rNatMul, r_neg_zero]
  | succ n ih =>
      simp only [rNatMul]
      rw [ih, r_neg_add_distrib]

private theorem rNatMul_mul_left (A : AssocRing) (n : Nat) (x y : A.R) :
    A.mul (rNatMul A n x) y = rNatMul A n (A.mul x y) := by
  induction n with
  | zero => simp only [rNatMul, r_zero_mul]
  | succ n ih =>
      simp only [rNatMul, A.right_distrib, ih]

private theorem rNatMul_mul_right (A : AssocRing) (n : Nat) (x y : A.R) :
    A.mul x (rNatMul A n y) = rNatMul A n (A.mul x y) := by
  induction n with
  | zero => simp only [rNatMul, r_mul_zero]
  | succ n ih =>
      simp only [rNatMul, A.left_distrib, ih]

private theorem rNatMul_mul (A : AssocRing) (m n : Nat) (x : A.R) :
    rNatMul A (m * n) x = rNatMul A n (rNatMul A m x) := by
  induction n with
  | zero => simp only [Nat.mul_zero, rNatMul]
  | succ n ih =>
      simp only [Nat.mul_succ, rNatMul]
      rw [rNatMul_add, ih]

private theorem rFinSum_add (A : AssocRing) : ∀ (r : Nat) (f g : Fin r → A.R),
    rFinSum A r (fun i => A.add (f i) (g i)) = A.add (rFinSum A r f) (rFinSum A r g)
  | 0, _, _ => by simp only [rFinSum, A.zero_add]
  | r + 1, f, g => by
      simp only [rFinSum]
      rw [rFinSum_add A r]
      rw [A.add_assoc, ← A.add_assoc (rFinSum A r _) (f _), A.add_comm (rFinSum A r _) (f _),
        A.add_assoc (f _), ← A.add_assoc]

private theorem rFinSum_neg (A : AssocRing) : ∀ (r : Nat) (f : Fin r → A.R),
    rFinSum A r (fun i => A.neg (f i)) = A.neg (rFinSum A r f)
  | 0, _ => by simp only [rFinSum, r_neg_zero]
  | r + 1, f => by
      simp only [rFinSum]
      rw [rFinSum_neg A r, r_neg_add_distrib]

private theorem rFinSum_const (A : AssocRing) : ∀ (r : Nat) (c : A.R),
    rFinSum A r (fun _ => c) = rNatMul A r c
  | 0, _ => rfl
  | r + 1, c => by
      simp only [rFinSum, rNatMul]
      rw [rFinSum_const A r c]

private theorem rFinSum_mul_right (A : AssocRing) : ∀ (r : Nat) (f : Fin r → A.R) (c : A.R),
    rFinSum A r (fun i => A.mul (f i) c) = A.mul (rFinSum A r f) c
  | 0, _, c => by simp only [rFinSum, r_zero_mul]
  | r + 1, f, c => by
      simp only [rFinSum, A.right_distrib]
      rw [rFinSum_mul_right A r]

private theorem rFinSum_mul_left (A : AssocRing) : ∀ (r : Nat) (c : A.R) (f : Fin r → A.R),
    rFinSum A r (fun i => A.mul c (f i)) = A.mul c (rFinSum A r f)
  | 0, c, _ => by simp only [rFinSum, r_mul_zero]
  | r + 1, c, f => by
      simp only [rFinSum, A.left_distrib]
      rw [rFinSum_mul_left A r]

private theorem rFinSum_ite_eq (A : AssocRing) : ∀ (r : Nat) (a : Fin r) (c : A.R),
    rFinSum A r (fun b => if b = a then c else A.zero) = c
  | 0, a, _ => Fin.elim0 a
  | r + 1, a, c => by
      simp only [rFinSum]
      if ha : a.1 < r then
        have hlast : (if (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = a then c else A.zero) = A.zero := by
          have hne : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ a := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne]
        have hfun : (fun i : Fin r =>
            if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 1)) = a then c else A.zero) =
            (fun i : Fin r => if i = ⟨a.1, ha⟩ then c else A.zero) := by
          funext i
          have hiff : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 1)) = a ↔ i = ⟨a.1, ha⟩ := by
            cases i; cases a; simp only [Fin.mk.injEq]
          if heq : i = ⟨a.1, ha⟩ then
            rw [if_pos (hiff.mpr heq), if_pos heq]
          else
            rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
        rw [hlast, hfun, rFinSum_ite_eq A r ⟨a.1, ha⟩ c, r_add_zero]
      else
        have haeq : a = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
        subst haeq
        have hlast : (if (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then c else A.zero) = c :=
          if_pos rfl
        have hfun : (fun i : Fin r =>
            if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then c else A.zero) =
            (fun _ => A.zero) := by
          funext i
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne]
        have hzero : rFinSum A r (fun _ => A.zero) = A.zero := by
          rw [rFinSum_const, rNatMul_zero]
        rw [hlast, hfun, hzero, A.zero_add]

private theorem part2_proof : Part2 := by
  intro A m n e heuler hminor
  have hterm : ∀ a b : Fin (m + 1),
      A.mul (e a b) (e b a) =
        A.add (A.add (A.mul (e b b) (e a a)) (e a a))
          (A.neg (if b = a then e a a else A.zero)) := by
    intro a b
    have hm := hminor a b b a
    rw [if_pos rfl] at hm
    have h1 := r_sub_eq_add_neg A _ _ _ hm
    unfold rSub at h1
    rw [h1, A.add_assoc]
    congr 1
    if hba : b = a then
      subst hba; simp only [ite_true]
    else
      simp only [if_neg hba]
  have hinner : ∀ a : Fin (m + 1),
      rFinSum A (m + 1) (fun b => A.mul (e a b) (e b a)) =
        A.add (A.mul (rNatMul A n A.one) (e a a)) (rNatMul A m (e a a)) := by
    intro a
    have hfun : (fun b => A.mul (e a b) (e b a)) =
        (fun b => A.add (A.add (A.mul (e b b) (e a a)) (e a a))
          (A.neg (if b = a then e a a else A.zero))) := funext (hterm a)
    rw [hfun, rFinSum_add, rFinSum_add, rFinSum_mul_right, heuler,
      rFinSum_const, rFinSum_neg, rFinSum_ite_eq]
    rw [A.add_assoc]
    congr 1
    simp only [rNatMul]
    rw [A.add_assoc, A.add_neg, r_add_zero]
  have houter : (fun a => rFinSum A (m + 1) (fun b => A.mul (e a b) (e b a))) =
      (fun a => A.add (A.mul (rNatMul A n A.one) (e a a)) (rNatMul A m (e a a))) :=
    funext hinner
  rw [houter, rFinSum_add, rFinSum_mul_left, heuler]
  have hrm : rFinSum A (m + 1) (fun a => rNatMul A m (e a a)) = rNatMul A m (rNatMul A n A.one) := by
    rw [← heuler]
    clear houter hinner hterm heuler hminor
    suffices ∀ (k : Nat) (g : Fin k → A.R),
        rFinSum A k (fun a => rNatMul A m (g a)) = rNatMul A m (rFinSum A k g) from
      this (m + 1) (fun a => e a a)
    intro k
    induction k with
    | zero =>
        intro _
        simp only [rFinSum]
        exact (rNatMul_zero A m).symm
    | succ k ih =>
        intro g
        simp only [rFinSum]
        rw [ih, rNatMul_distrib]
  rw [hrm, rNatMul_mul_left, rNatMul_mul_right, A.one_mul, ← rNatMul_mul, ← rNatMul_mul,
    ← rNatMul_add]
  have hnat : n * n + n * m = n * (n + m) := by ring
  rw [hnat]

private theorem part3_proof : Part3 := by
  intro A n e00 e01 e10 e11 hcomm hbr heuler
  dsimp only
  have hef : A.mul e01 e10 = A.add (A.mul e10 e01) (rSub A e00 e11) :=
    r_sub_eq_add_neg A _ _ _ hbr
  have hE : rNatMul A n A.one = A.add e00 e11 := heuler.symm
  have hnn2 : rNatMul A (n * (n + 2)) A.one =
      A.add (A.mul (A.add e00 e11) (A.add e00 e11)) (rNatMul A 2 (A.add e00 e11)) := by
    have h1 : n * (n + 2) = n * n + n * 2 := by ring
    rw [h1, rNatMul_add, rNatMul_mul, rNatMul_mul]
    congr 1
    · rw [← hE, rNatMul_mul_left, rNatMul_mul_right, A.one_mul]
    · rw [hE]
  rw [hnn2]
  apply r_add_cancel_right A (c := A.add (A.mul (rSub A e00 e11) (rSub A e00 e11))
    (rNatMul A 2 (A.add (A.mul e01 e10) (A.mul e10 e01))))
  unfold rSub
  rw [A.add_assoc (A.add (A.mul (A.add e00 e11) (A.add e00 e11)) (rNatMul A 2 (A.add e00 e11))),
    r_neg_add, r_add_zero]
  have hh2 : A.mul (A.add e00 (A.neg e11)) (A.add e00 (A.neg e11)) =
      A.add (A.add (A.mul e00 e00) (A.mul e11 e11))
        (A.neg (rNatMul A 2 (A.mul e00 e11))) := by
    rw [A.left_distrib, A.right_distrib, A.right_distrib,
      r_mul_neg, r_neg_mul, r_mul_neg, r_neg_mul, r_neg_neg, ← hcomm]
    simp only [rNatMul, A.zero_add, r_neg_add_distrib]
    rw [A.add_assoc (A.mul e00 e00), ← A.add_assoc (A.neg (A.mul e00 e11)),
      A.add_comm (A.add (A.neg (A.mul e00 e11)) (A.neg (A.mul e00 e11))) (A.mul e11 e11),
      ← A.add_assoc]
  have hE2 : A.mul (A.add e00 e11) (A.add e00 e11) =
      A.add (A.add (A.mul e00 e00) (A.mul e11 e11)) (rNatMul A 2 (A.mul e00 e11)) := by
    rw [A.left_distrib, A.right_distrib, A.right_distrib, ← hcomm]
    simp only [rNatMul, A.zero_add]
    rw [A.add_assoc (A.mul e00 e00), ← A.add_assoc (A.mul e00 e11),
      A.add_comm (A.add (A.mul e00 e11) (A.mul e00 e11)) (A.mul e11 e11),
      ← A.add_assoc]
  rw [hh2, hE2, hef]
  unfold rSub
  rw [rNatMul_distrib, rNatMul_distrib, rNatMul_neg,
    rNatMul_distrib, rNatMul_distrib, rNatMul_distrib, rNatMul_neg]
  have h42 : ∀ x : A.R, A.add (rNatMul A 4 x) (A.neg (rNatMul A 2 x)) = rNatMul A 2 x := fun x => by
    have h4 : rNatMul A 4 x = A.add (rNatMul A 2 x) (rNatMul A 2 x) := rNatMul_add A 2 2 x
    rw [h4, A.add_assoc, A.add_neg, r_add_zero]
  have h42_zero : ∀ x : A.R,
      A.add (A.neg (rNatMul A 4 x)) (A.add (rNatMul A 2 x) (rNatMul A 2 x)) = A.zero := fun x => by
    have h4 : rNatMul A 4 x = A.add (rNatMul A 2 x) (rNatMul A 2 x) := rNatMul_add A 2 2 x
    rw [← h4, r_neg_add]
  set S2 := A.add (A.mul e00 e00) (A.mul e11 e11)
  set P := A.mul e00 e11
  set FE := A.mul e10 e01
  have hfe_term :
      A.add (A.add (rNatMul A 2 FE) (A.add (rNatMul A 2 e00) (A.neg (rNatMul A 2 e11)))) (rNatMul A 2 FE) =
      A.add (A.add (rNatMul A 2 FE) (rNatMul A 2 FE)) (A.add (rNatMul A 2 e00) (A.neg (rNatMul A 2 e11))) := by
    rw [A.add_assoc (rNatMul A 2 FE),
      A.add_comm (A.add (rNatMul A 2 e00) (A.neg (rNatMul A 2 e11))) (rNatMul A 2 FE),
      ← A.add_assoc]
  rw [hfe_term]
  -- Pair up `(4P, -2P)`, `(-4FE, 2FE + 2FE)`, and `(4e11, -2e11)` step by step:
  have hpair : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ y₄ : A.R),
      A.add (A.add (A.add x₁ x₂) x₃) (A.add (A.add y₁ y₂) (A.add y₃ y₄)) =
      A.add (A.add y₁ (A.add x₁ y₂)) (A.add (A.add x₂ y₃) (A.add x₃ y₄)) := by
    intro x₁ x₂ x₃ y₁ y₂ y₃ y₄
    rw [A.add_assoc x₁ x₂ x₃, A.add_assoc x₁,
      r_add_left_comm A (A.add x₂ x₃) (A.add y₁ y₂),
      ← A.add_assoc x₁ (A.add y₁ y₂),
      r_add_left_comm A x₁ y₁ y₂]
    congr 1
    rw [A.add_assoc x₂ x₃, r_add_left_comm A x₃ y₃ y₄, ← A.add_assoc]
  rw [hpair, h42 P, h42_zero FE, A.zero_add]
  congr 1
  rw [r_add_left_comm A (rNatMul A 4 e11) (rNatMul A 2 e00), h42 e11, ← rNatMul_distrib]

/-! ## Part 4: Classical Limit and Minimal Nilpotent Orbit Closure -/

private theorem symMat_sq (r : Nat) (x ξ : Fin r → Int) (a b : Fin r) :
    finIntSum r (fun p => symMat x ξ a p * symMat x ξ p b) =
      finIntSum r (fun p => symMat x ξ p p) * symMat x ξ a b := by
  unfold symMat
  suffices ∀ (k : Nat) (u v : Fin k → Int) (xa ξb : Int),
      finIntSum k (fun p => (xa * v p) * (u p * ξb)) =
        finIntSum k (fun p => u p * v p) * (xa * ξb) from
    this r x ξ (x a) (ξ b)
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [finIntSum]
  | succ k ih =>
      intro u v xa ξb
      simp only [finIntSum]
      rw [ih]
      ring

private theorem part4_proof : Part4 := by
  refine ⟨?_, symMat_sq, ?_⟩
  · intro r x ξ i j k l
    unfold symMat
    ring
  · intro r x ξ htr a b
    rw [symMat_sq, htr]
    ring

end OMA.S_mo_374875

theorem OMA.solution : type_of% @OMA.S_mo_374875.main :=
  ⟨OMA.S_mo_374875.part1_proof, OMA.S_mo_374875.part2_proof,
   OMA.S_mo_374875.part3_proof, OMA.S_mo_374875.part4_proof⟩
