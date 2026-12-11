import OMAStatements.S_mo_470476

namespace OMA.P_mo_470476

open OMA.S_mo_470476

/-!
# Proof of Inverse Direction of Hodge Index Theorem (mo-470476)
-/

private lemma finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private lemma finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

private lemma finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    ring

private lemma finSum_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    finSum n (fun i => a * f i) = a * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    ring

private lemma finSum4 (f : Fin 4 → Int) :
    finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  have h : finSum 4 f = 0 + f 0 + f 1 + f 2 + f 3 := rfl
  rw [h, Int.zero_add]

private lemma finSum_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, finSum, add_zero]
    apply finSum_congr
    intro i; rfl
  | succ m ih =>
    have hstep : finSum (a + (m + 1)) f =
        finSum (a + m) (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) +
        f ⟨a + m, Nat.lt_succ_self (a + m)⟩ := rfl
    rw [hstep, ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
    have htail : finSum (m + 1) (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) =
        finSum m (fun j => f ⟨a + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt a)⟩) +
        f ⟨a + m, Nat.lt_succ_self (a + m)⟩ := rfl
    rw [htail]
    ring

private lemma finSum_single {n : Nat} (k : Fin n) (a : Int) :
    finSum n (fun i => if i = k then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k.val = m
    · have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hk_eq
      have h0 : finSum m (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then a else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero m
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h
            have hv : i.val = m := congrArg Fin.val h
            omega
          simp [hne]
      rw [h0]
      simp
    · have hlt : k.val < m := by omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro h
        have hv : m = k.val := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte, add_zero]
      rw [finSum_congr (g := fun i : Fin m => if i = k' then a else 0)]
      · exact ih k'
      · intro i
        by_cases hi : i = k'
        · subst hi; simp [hk_eq]
        · have hne2 : i.castSucc ≠ k := by
            intro h
            apply hi
            exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
          simp [hi, hne2]

private lemma finSum_single_symm {n : Nat} (k : Fin n) (a : Int) :
    finSum n (fun i => if k = i then a else 0) = a := by
  rw [finSum_congr (g := fun i => if i = k then a else 0)]
  · exact finSum_single k a
  · intro i
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := fun h'' => h h''.symm
      simp [h, h']

private lemma isEvenLattice_of_symm_even_diag {n : Nat} {M : Fin n → Fin n → Int}
    (hsym : IsSymmetric n M) (hdiag : ∀ i : Fin n, 2 ∣ M i i) :
    IsEvenLattice n M := by
  induction n with
  | zero =>
    intro v
    simp [quadForm, bilinForm, finSum]
  | succ m ih =>
    intro v
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let M' : Fin m → Fin m → Int := fun i j => M i.castSucc j.castSucc
    let v' : Fin m → Int := fun i => v i.castSucc
    have hsym' : IsSymmetric m M' := fun i j => hsym i.castSucc j.castSucc
    have hdiag' : ∀ i : Fin m, 2 ∣ M' i i := fun i => hdiag i.castSucc
    have hih : 2 ∣ quadForm m M' v' := ih hsym' hdiag' v'
    have hcross :
        finSum m (fun i => v i.castSucc * (M i.castSucc last * v last)) =
        v last * finSum m (fun i => M last i.castSucc * v i.castSucc) := by
      rw [← finSum_mul_left]
      apply finSum_congr
      intro i
      rw [hsym i.castSucc last]
      ring
    have hexpand :
        quadForm (m + 1) M v =
          quadForm m M' v' +
          2 * (v last * finSum m (fun i => M last i.castSucc * v i.castSucc)) +
          M last last * (v last * v last) := by
      unfold quadForm bilinForm
      simp only [finSum]
      have hsplit :
          finSum m (fun i => v i.castSucc * (finSum m (fun j => M i.castSucc j.castSucc * v j.castSucc) +
            M i.castSucc last * v last)) =
          finSum m (fun i => v i.castSucc * finSum m (fun j => M i.castSucc j.castSucc * v j.castSucc)) +
          finSum m (fun i => v i.castSucc * (M i.castSucc last * v last)) := by
        rw [← finSum_add]
        apply finSum_congr
        intro i
        ring
      rw [hsplit, hcross]
      ring
    rw [hexpand]
    rcases hih with ⟨a, ha⟩
    rcases hdiag last with ⟨b, hb⟩
    refine ⟨a + v last * finSum m (fun i => M last i.castSucc * v i.castSucc) + b * (v last * v last), ?_⟩
    rw [ha, hb]
    ring

/-! ### Fast alternating-form proof of `det4 (matMul 4 A B) = det4 A * det4 B` -/

private def alt4 (r0 r1 r2 r3 : Fin 4 → Int) : Int :=
  r0 0 * det3 (r1 1) (r1 2) (r1 3) (r2 1) (r2 2) (r2 3) (r3 1) (r3 2) (r3 3) -
  r0 1 * det3 (r1 0) (r1 2) (r1 3) (r2 0) (r2 2) (r2 3) (r3 0) (r3 2) (r3 3) +
  r0 2 * det3 (r1 0) (r1 1) (r1 3) (r2 0) (r2 1) (r2 3) (r3 0) (r3 1) (r3 3) -
  r0 3 * det3 (r1 0) (r1 1) (r1 2) (r2 0) (r2 1) (r2 2) (r3 0) (r3 1) (r3 2)

private lemma alt4_lin0 (c0 c1 c2 c3 : Int) (b0 b1 b2 b3 r1 r2 r3 : Fin 4 → Int) :
    alt4 (fun j => c0 * b0 j + c1 * b1 j + c2 * b2 j + c3 * b3 j) r1 r2 r3 =
    c0 * alt4 b0 r1 r2 r3 + c1 * alt4 b1 r1 r2 r3 +
    c2 * alt4 b2 r1 r2 r3 + c3 * alt4 b3 r1 r2 r3 := by
  simp only [alt4]; ring

private lemma alt4_lin1 (c0 c1 c2 c3 : Int) (r0 b0 b1 b2 b3 r2 r3 : Fin 4 → Int) :
    alt4 r0 (fun j => c0 * b0 j + c1 * b1 j + c2 * b2 j + c3 * b3 j) r2 r3 =
    c0 * alt4 r0 b0 r2 r3 + c1 * alt4 r0 b1 r2 r3 +
    c2 * alt4 r0 b2 r2 r3 + c3 * alt4 r0 b3 r2 r3 := by
  simp only [alt4, det3]; ring

private lemma alt4_lin2 (c0 c1 c2 c3 : Int) (r0 r1 b0 b1 b2 b3 r3 : Fin 4 → Int) :
    alt4 r0 r1 (fun j => c0 * b0 j + c1 * b1 j + c2 * b2 j + c3 * b3 j) r3 =
    c0 * alt4 r0 r1 b0 r3 + c1 * alt4 r0 r1 b1 r3 +
    c2 * alt4 r0 r1 b2 r3 + c3 * alt4 r0 r1 b3 r3 := by
  simp only [alt4, det3]; ring

private lemma alt4_lin3 (c0 c1 c2 c3 : Int) (r0 r1 r2 b0 b1 b2 b3 : Fin 4 → Int) :
    alt4 r0 r1 r2 (fun j => c0 * b0 j + c1 * b1 j + c2 * b2 j + c3 * b3 j) =
    c0 * alt4 r0 r1 r2 b0 + c1 * alt4 r0 r1 r2 b1 +
    c2 * alt4 r0 r1 r2 b2 + c3 * alt4 r0 r1 r2 b3 := by
  simp only [alt4, det3]; ring

private lemma alt4_swap01 (r0 r1 r2 r3 : Fin 4 → Int) :
    alt4 r1 r0 r2 r3 = -alt4 r0 r1 r2 r3 := by
  simp only [alt4, det3]; ring

private lemma alt4_swap12 (r0 r1 r2 r3 : Fin 4 → Int) :
    alt4 r0 r2 r1 r3 = -alt4 r0 r1 r2 r3 := by
  simp only [alt4, det3]; ring

private lemma alt4_swap23 (r0 r1 r2 r3 : Fin 4 → Int) :
    alt4 r0 r1 r3 r2 = -alt4 r0 r1 r2 r3 := by
  simp only [alt4, det3]; ring

private lemma alt4_eq01 (r r2 r3 : Fin 4 → Int) : alt4 r r r2 r3 = 0 := by
  have h := alt4_swap01 r r r2 r3; omega

private lemma alt4_eq12 (r0 r r3 : Fin 4 → Int) : alt4 r0 r r r3 = 0 := by
  have h := alt4_swap12 r0 r r r3; omega

private lemma alt4_eq23 (r0 r1 r : Fin 4 → Int) : alt4 r0 r1 r r = 0 := by
  have h := alt4_swap23 r0 r1 r r; omega

private lemma alt4_eq02 (r r1 r3 : Fin 4 → Int) : alt4 r r1 r r3 = 0 := by
  rw [← Int.neg_neg (alt4 r r1 r r3), ← alt4_swap01, alt4_eq12]; rfl

private lemma alt4_eq03 (r r1 r2 : Fin 4 → Int) : alt4 r r1 r2 r = 0 := by
  rw [← Int.neg_neg (alt4 r r1 r2 r), ← alt4_swap23, alt4_eq02]; rfl

private lemma alt4_eq13 (r0 r r2 : Fin 4 → Int) : alt4 r0 r r2 r = 0 := by
  rw [← Int.neg_neg (alt4 r0 r r2 r), ← alt4_swap12, alt4_eq23]; rfl

private lemma det4_mul (A B : Fin 4 → Fin 4 → Int) :
    det4 (matMul 4 A B) = det4 A * det4 B := by
  have hrow : ∀ i : Fin 4, matMul 4 A B i =
      fun j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
    intro i; funext j; exact finSum4 (fun k => A i k * B k j)
  have h0 : det4 (matMul 4 A B) =
      alt4 (matMul 4 A B 0) (matMul 4 A B 1) (matMul 4 A B 2) (matMul 4 A B 3) := rfl
  have hbase : alt4 (B 0) (B 1) (B 2) (B 3) = det4 B := rfl
  have h0123 : alt4 (B 0) (B 1) (B 2) (B 3) = det4 B := hbase
  have h0132 : alt4 (B 0) (B 1) (B 3) (B 2) = -det4 B := by rw [alt4_swap23, hbase]
  have h0213 : alt4 (B 0) (B 2) (B 1) (B 3) = -det4 B := by rw [alt4_swap12, hbase]
  have h0231 : alt4 (B 0) (B 2) (B 3) (B 1) = det4 B := by rw [alt4_swap23, alt4_swap12, hbase]; ring
  have h0312 : alt4 (B 0) (B 3) (B 1) (B 2) = det4 B := by rw [alt4_swap12, alt4_swap23, hbase]; ring
  have h0321 : alt4 (B 0) (B 3) (B 2) (B 1) = -det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap23, hbase]; ring
  have h1023 : alt4 (B 1) (B 0) (B 2) (B 3) = -det4 B := by rw [alt4_swap01, hbase]
  have h1032 : alt4 (B 1) (B 0) (B 3) (B 2) = det4 B := by rw [alt4_swap01, alt4_swap23, hbase]; ring
  have h1203 : alt4 (B 1) (B 2) (B 0) (B 3) = det4 B := by rw [alt4_swap12, alt4_swap01, hbase]; ring
  have h1230 : alt4 (B 1) (B 2) (B 3) (B 0) = -det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap01, hbase]; ring
  have h1302 : alt4 (B 1) (B 3) (B 0) (B 2) = -det4 B := by rw [alt4_swap12, alt4_swap01, alt4_swap23, hbase]; ring
  have h1320 : alt4 (B 1) (B 3) (B 2) (B 0) = det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap01, alt4_swap23, hbase]; ring
  have h2013 : alt4 (B 2) (B 0) (B 1) (B 3) = det4 B := by rw [alt4_swap01, alt4_swap12, hbase]; ring
  have h2031 : alt4 (B 2) (B 0) (B 3) (B 1) = -det4 B := by rw [alt4_swap01, alt4_swap23, alt4_swap12, hbase]; ring
  have h2103 : alt4 (B 2) (B 1) (B 0) (B 3) = -det4 B := by rw [alt4_swap12, alt4_swap01, alt4_swap12, hbase]; ring
  have h2130 : alt4 (B 2) (B 1) (B 3) (B 0) = det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap01, alt4_swap12, hbase]; ring
  have h2301 : alt4 (B 2) (B 3) (B 0) (B 1) = det4 B := by rw [alt4_swap12, alt4_swap01, alt4_swap23, alt4_swap12, hbase]; ring
  have h2310 : alt4 (B 2) (B 3) (B 1) (B 0) = -det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap01, alt4_swap23, alt4_swap12, hbase]; ring
  have h3012 : alt4 (B 3) (B 0) (B 1) (B 2) = -det4 B := by rw [alt4_swap01, alt4_swap12, alt4_swap23, hbase]; ring
  have h3021 : alt4 (B 3) (B 0) (B 2) (B 1) = det4 B := by rw [alt4_swap01, alt4_swap23, alt4_swap12, alt4_swap23, hbase]; ring
  have h3102 : alt4 (B 3) (B 1) (B 0) (B 2) = det4 B := by rw [alt4_swap12, alt4_swap01, alt4_swap12, alt4_swap23, hbase]; ring
  have h3120 : alt4 (B 3) (B 1) (B 2) (B 0) = -det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap01, alt4_swap12, alt4_swap23, hbase]; ring
  have h3201 : alt4 (B 3) (B 2) (B 0) (B 1) = -det4 B := by rw [alt4_swap12, alt4_swap01, alt4_swap23, alt4_swap12, alt4_swap23, hbase]; ring
  have h3210 : alt4 (B 3) (B 2) (B 1) (B 0) = det4 B := by rw [alt4_swap23, alt4_swap12, alt4_swap01, alt4_swap23, alt4_swap12, alt4_swap23, hbase]; ring
  rw [h0, hrow 0, hrow 1, hrow 2, hrow 3]
  rw [alt4_lin0]
  simp only [alt4_lin1]
  simp only [alt4_eq01, mul_zero, add_zero, zero_add]
  simp only [alt4_lin2]
  simp only [alt4_eq02, alt4_eq12, mul_zero, add_zero, zero_add]
  simp only [alt4_lin3]
  simp only [alt4_eq03, alt4_eq13, alt4_eq23, mul_zero, add_zero, zero_add]
  rw [h0123, h0132, h0213, h0231, h0312, h0321,
      h1023, h1032, h1203, h1230, h1302, h1320,
      h2013, h2031, h2103, h2130, h2301, h2310,
      h3012, h3021, h3102, h3120, h3201, h3210]
  simp only [det4, det3]
  ring

private lemma det4_id : det4 (matId 4) = 1 := by
  decide

private lemma int_mul_eq_one {a b : Int} (h : a * b = 1) : a = 1 ∨ a = -1 := by
  have hab : a.natAbs * b.natAbs = 1 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using this
  have ha : a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hab
  omega

private lemma det4_of_unimodular (M : Fin 4 → Fin 4 → Int) (h : IsUnimodular 4 M) :
    det4 M = 1 ∨ det4 M = -1 := by
  rcases h with ⟨N, hMN, _⟩
  have hdet : det4 M * det4 N = 1 := by
    rw [← det4_mul, hMN, det4_id]
  exact int_mul_eq_one hdet

private lemma det4_targetMat : det4 targetMat = -12 := by
  decide

private lemma not_unimodular_targetMat : ¬ IsUnimodular 4 targetMat := by
  intro h
  have hd := det4_of_unimodular targetMat h
  rw [det4_targetMat] at hd
  omega

private def sigP : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 5
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => -2
  | ⟨3, _⟩, ⟨3, _⟩ => -1

private def sigQ : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 3
  | ⟨0, _⟩, ⟨1, _⟩ => 5
  | ⟨0, _⟩, ⟨2, _⟩ => 5
  | ⟨0, _⟩, ⟨3, _⟩ => 5
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 9
  | ⟨1, _⟩, ⟨2, _⟩ => -9
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 3
  | ⟨2, _⟩, ⟨2, _⟩ => 3
  | ⟨2, _⟩, ⟨3, _⟩ => -6
  | ⟨3, _⟩, ⟨0, _⟩ => 3
  | ⟨3, _⟩, ⟨1, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, ⟨3, _⟩ => -1

private def sigD : Fin 4 → Int
  | ⟨0, _⟩ => 18
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => -12
  | ⟨3, _⟩ => -18

private lemma hodge_sig_targetMat : HasHodgeSignature 4 targetMat := by
  refine ⟨sigP, sigQ, 18, sigD, by decide, ?_, ?_, ?_, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide

private lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by ring
    omega

private lemma int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases h : 0 < x
  · have h1 : 1 ≤ x := by omega
    have h2 : 1 * 1 ≤ x * x := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  · have h1 : 1 ≤ -x := by omega
    have h2 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := by ring
    omega

private lemma targetMat_orth_neg_def :
    let e : Fin 4 → Int := fun _ => 1
    0 < quadForm 4 targetMat e ∧
    ∀ v : Fin 4 → Int, bilinForm 4 targetMat e v = 0 →
      (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0 := by
  refine ⟨by decide, ?_⟩
  intro v horth hne
  have hlin : 3 * v 0 + 5 * (v 1 + v 2 + v 3) = 0 := by
    have h0 : bilinForm 4 targetMat (fun _ => 1) v = 3 * v 0 + 5 * (v 1 + v 2 + v 3) := by
      simp only [bilinForm, finSum4]
      change 1 * (0 * v 0 + 1 * v 1 + 1 * v 2 + 1 * v 3) +
        1 * (1 * v 0 + 0 * v 1 + 2 * v 2 + 2 * v 3) +
        1 * (1 * v 0 + 2 * v 1 + 0 * v 2 + 2 * v 3) +
        1 * (1 * v 0 + 2 * v 1 + 2 * v 2 + 0 * v 3) = _
      ring
    omega
  have hq : 3 * quadForm 4 targetMat v =
      -4 * ((v 1 + v 2 + v 3) * (v 1 + v 2 + v 3)) -
      6 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) +
      2 * (v 1 + v 2 + v 3) * (3 * v 0 + 5 * (v 1 + v 2 + v 3)) := by
    simp only [quadForm, bilinForm, finSum4]
    change 3 * (v 0 * (0 * v 0 + 1 * v 1 + 1 * v 2 + 1 * v 3) +
      v 1 * (1 * v 0 + 0 * v 1 + 2 * v 2 + 2 * v 3) +
      v 2 * (1 * v 0 + 2 * v 1 + 0 * v 2 + 2 * v 3) +
      v 3 * (1 * v 0 + 2 * v 1 + 2 * v 2 + 0 * v 3)) = _
    ring
  rw [hlin] at hq
  have hs0 : 0 ≤ (v 1 + v 2 + v 3) * (v 1 + v 2 + v 3) := int_sq_nonneg _
  have h1 : 0 ≤ v 1 * v 1 := int_sq_nonneg _
  have h2 : 0 ≤ v 2 * v 2 := int_sq_nonneg _
  have h3 : 0 ≤ v 3 * v 3 := int_sq_nonneg _
  have hpos : 1 ≤ v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    rcases hne with ⟨i, hi⟩
    match i with
    | ⟨0, _⟩ =>
      by_cases h123 : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0
      · rcases h123 with ⟨hv1, hv2, hv3⟩
        have hv0 : v 0 ≠ 0 := hi
        omega
      · by_cases hv1 : v 1 ≠ 0
        · have := int_sq_pos_of_ne_zero hv1; omega
        · by_cases hv2 : v 2 ≠ 0
          · have := int_sq_pos_of_ne_zero hv2; omega
          · have hv3 : v 3 ≠ 0 := by omega
            have := int_sq_pos_of_ne_zero hv3; omega
    | ⟨1, _⟩ =>
      have hv1 : v 1 ≠ 0 := hi
      have := int_sq_pos_of_ne_zero hv1; omega
    | ⟨2, _⟩ =>
      have hv2 : v 2 ≠ 0 := hi
      have := int_sq_pos_of_ne_zero hv2; omega
    | ⟨3, _⟩ =>
      have hv3 : v 3 ≠ 0 := hi
      have := int_sq_pos_of_ne_zero hv3; omega
  have hq' : 3 * quadForm 4 targetMat v =
      -4 * ((v 1 + v 2 + v 3) * (v 1 + v 2 + v 3)) -
      6 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) := by
    rw [hq]; ring
  omega

private lemma dvd_neg_iff {k a : Int} (h : k ∣ -a) : k ∣ a := by
  rcases h with ⟨q, hq⟩
  exact ⟨-q, by rw [← Int.neg_neg a, hq]; ring⟩

/-- Embedding of `M₀` into `Pic(Bl₆(ℙ¹ × ℙ¹))`. -/
private def blQuadCols : Fin 4 → Fin 8 → Int
  | ⟨0, _⟩, r => if r.val = 0 then 1 else 0
  | ⟨1, _⟩, r => if r.val = 0 ∨ r.val = 1 then 1 else if r.val = 2 ∨ r.val = 3 then -1 else 0
  | ⟨2, _⟩, r => if r.val = 0 ∨ r.val = 1 then 1 else if r.val = 4 ∨ r.val = 5 then -1 else 0
  | ⟨3, _⟩, r => if r.val = 0 ∨ r.val = 1 then 1 else if r.val = 6 ∨ r.val = 7 then -1 else 0

private lemma blQuad_realization :
    ∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blQuadMat 6) (cols i) +
          bilinForm 8 (blQuadMat 6) (cols i) (blQuadCanonical 6) = -2 ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling1 6) ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling2 6) := by
  refine ⟨blQuadCols, ⟨by decide, ?_⟩, by decide⟩
  intro k v _ hdiv i
  have hv1 : k ∣ v 1 := by
    apply dvd_neg_iff
    have h := hdiv ⟨2, by decide⟩
    have heq : finSum 4 (fun j => v j * blQuadCols j ⟨2, by decide⟩) = -v 1 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * (-1) + v 2 * 0 + v 3 * 0 = -v 1
      ring
    rwa [heq] at h
  have hv2 : k ∣ v 2 := by
    apply dvd_neg_iff
    have h := hdiv ⟨4, by decide⟩
    have heq : finSum 4 (fun j => v j * blQuadCols j ⟨4, by decide⟩) = -v 2 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 0 + v 2 * (-1) + v 3 * 0 = -v 2
      ring
    rwa [heq] at h
  have hv3 : k ∣ v 3 := by
    apply dvd_neg_iff
    have h := hdiv ⟨6, by decide⟩
    have heq : finSum 4 (fun j => v j * blQuadCols j ⟨6, by decide⟩) = -v 3 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 0 + v 2 * 0 + v 3 * (-1) = -v 3
      ring
    rwa [heq] at h
  have hr0 : k ∣ v 0 + v 1 + v 2 + v 3 := by
    have h := hdiv ⟨0, by decide⟩
    have heq : finSum 4 (fun j => v j * blQuadCols j ⟨0, by decide⟩) = v 0 + v 1 + v 2 + v 3 := by
      rw [finSum4]
      change v 0 * 1 + v 1 * 1 + v 2 * 1 + v 3 * 1 = v 0 + v 1 + v 2 + v 3
      ring
    rwa [heq] at h
  have hv0 : k ∣ v 0 := by
    rcases hr0 with ⟨q0, hq0⟩
    rcases hv1 with ⟨q1, hq1⟩
    rcases hv2 with ⟨q2, hq2⟩
    rcases hv3 with ⟨q3, hq3⟩
    refine ⟨q0 - q1 - q2 - q3, ?_⟩
    have hsum : v 0 = (v 0 + v 1 + v 2 + v 3) - v 1 - v 2 - v 3 := by ring
    rw [hsum, hq0, hq1, hq2, hq3]
    ring
  match i with
  | ⟨0, _⟩ => exact hv0
  | ⟨1, _⟩ => exact hv1
  | ⟨2, _⟩ => exact hv2
  | ⟨3, _⟩ => exact hv3

/-- Embedding of `M₀` into `Pic(Bl₇(ℙ²))`. -/
private def blP2Cols : Fin 4 → Fin 8 → Int
  | ⟨0, _⟩, r => if r.val = 0 then 1 else if r.val = 1 then -1 else 0
  | ⟨1, _⟩, r => if r.val = 0 then 1 else if r.val = 3 then -1 else 0
  | ⟨2, _⟩, r => if r.val = 0 then 2 else if r.val = 1 ∨ r.val = 2 ∨ r.val = 4 ∨ r.val = 5 then -1 else 0
  | ⟨3, _⟩, r => if r.val = 0 then 2 else if r.val = 1 ∨ r.val = 2 ∨ r.val = 6 ∨ r.val = 7 then -1 else 0

private lemma blP2_realization :
    ∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blP2Mat 7) (cols i) +
          bilinForm 8 (blP2Mat 7) (cols i) (blP2Canonical 7) = -2 ∧
        0 < bilinForm 8 (blP2Mat 7) (cols i) (blP2Hyperplane 7) := by
  refine ⟨blP2Cols, ⟨by decide, ?_⟩, by decide⟩
  intro k v _ hdiv i
  have hv1 : k ∣ v 1 := by
    apply dvd_neg_iff
    have h := hdiv ⟨3, by decide⟩
    have heq : finSum 4 (fun j => v j * blP2Cols j ⟨3, by decide⟩) = -v 1 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * (-1) + v 2 * 0 + v 3 * 0 = -v 1
      ring
    rwa [heq] at h
  have hv2 : k ∣ v 2 := by
    apply dvd_neg_iff
    have h := hdiv ⟨4, by decide⟩
    have heq : finSum 4 (fun j => v j * blP2Cols j ⟨4, by decide⟩) = -v 2 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 0 + v 2 * (-1) + v 3 * 0 = -v 2
      ring
    rwa [heq] at h
  have hv3 : k ∣ v 3 := by
    apply dvd_neg_iff
    have h := hdiv ⟨6, by decide⟩
    have heq : finSum 4 (fun j => v j * blP2Cols j ⟨6, by decide⟩) = -v 3 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 0 + v 2 * 0 + v 3 * (-1) = -v 3
      ring
    rwa [heq] at h
  have hr0 : k ∣ v 0 + v 1 + 2 * v 2 + 2 * v 3 := by
    have h := hdiv ⟨0, by decide⟩
    have heq : finSum 4 (fun j => v j * blP2Cols j ⟨0, by decide⟩) =
        v 0 + v 1 + 2 * v 2 + 2 * v 3 := by
      rw [finSum4]
      change v 0 * 1 + v 1 * 1 + v 2 * 2 + v 3 * 2 = v 0 + v 1 + 2 * v 2 + 2 * v 3
      ring
    rwa [heq] at h
  have hv0 : k ∣ v 0 := by
    rcases hr0 with ⟨q0, hq0⟩
    rcases hv1 with ⟨q1, hq1⟩
    rcases hv2 with ⟨q2, hq2⟩
    rcases hv3 with ⟨q3, hq3⟩
    refine ⟨q0 - q1 - 2 * q2 - 2 * q3, ?_⟩
    have hsum : v 0 = (v 0 + v 1 + 2 * v 2 + 2 * v 3) - v 1 - 2 * v 2 - 2 * v 3 := by ring
    rw [hsum, hq0, hq1, hq2, hq3]
    ring
  match i with
  | ⟨0, _⟩ => exact hv0
  | ⟨1, _⟩ => exact hv1
  | ⟨2, _⟩ => exact hv2
  | ⟨3, _⟩ => exact hv3

/-- Exact integer inverse of `E₈(-1)`. -/
private def negE8InvMat : Fin 8 → Fin 8 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => -4 | ⟨0, _⟩, ⟨1, _⟩ => -7 | ⟨0, _⟩, ⟨2, _⟩ => -10 | ⟨0, _⟩, ⟨3, _⟩ => -8
  | ⟨0, _⟩, ⟨4, _⟩ => -6 | ⟨0, _⟩, ⟨5, _⟩ => -4 | ⟨0, _⟩, ⟨6, _⟩ => -2  | ⟨0, _⟩, ⟨7, _⟩ => -5
  | ⟨1, _⟩, ⟨0, _⟩ => -7 | ⟨1, _⟩, ⟨1, _⟩ => -14 | ⟨1, _⟩, ⟨2, _⟩ => -20 | ⟨1, _⟩, ⟨3, _⟩ => -16
  | ⟨1, _⟩, ⟨4, _⟩ => -12 | ⟨1, _⟩, ⟨5, _⟩ => -8 | ⟨1, _⟩, ⟨6, _⟩ => -4 | ⟨1, _⟩, ⟨7, _⟩ => -10
  | ⟨2, _⟩, ⟨0, _⟩ => -10 | ⟨2, _⟩, ⟨1, _⟩ => -20 | ⟨2, _⟩, ⟨2, _⟩ => -30 | ⟨2, _⟩, ⟨3, _⟩ => -24
  | ⟨2, _⟩, ⟨4, _⟩ => -18 | ⟨2, _⟩, ⟨5, _⟩ => -12 | ⟨2, _⟩, ⟨6, _⟩ => -6 | ⟨2, _⟩, ⟨7, _⟩ => -15
  | ⟨3, _⟩, ⟨0, _⟩ => -8 | ⟨3, _⟩, ⟨1, _⟩ => -16 | ⟨3, _⟩, ⟨2, _⟩ => -24 | ⟨3, _⟩, ⟨3, _⟩ => -20
  | ⟨3, _⟩, ⟨4, _⟩ => -15 | ⟨3, _⟩, ⟨5, _⟩ => -10 | ⟨3, _⟩, ⟨6, _⟩ => -5 | ⟨3, _⟩, ⟨7, _⟩ => -12
  | ⟨4, _⟩, ⟨0, _⟩ => -6 | ⟨4, _⟩, ⟨1, _⟩ => -12 | ⟨4, _⟩, ⟨2, _⟩ => -18 | ⟨4, _⟩, ⟨3, _⟩ => -15
  | ⟨4, _⟩, ⟨4, _⟩ => -12 | ⟨4, _⟩, ⟨5, _⟩ => -8 | ⟨4, _⟩, ⟨6, _⟩ => -4 | ⟨4, _⟩, ⟨7, _⟩ => -9
  | ⟨5, _⟩, ⟨0, _⟩ => -4 | ⟨5, _⟩, ⟨1, _⟩ => -8 | ⟨5, _⟩, ⟨2, _⟩ => -12 | ⟨5, _⟩, ⟨3, _⟩ => -10
  | ⟨5, _⟩, ⟨4, _⟩ => -8 | ⟨5, _⟩, ⟨5, _⟩ => -6 | ⟨5, _⟩, ⟨6, _⟩ => -3 | ⟨5, _⟩, ⟨7, _⟩ => -6
  | ⟨6, _⟩, ⟨0, _⟩ => -2 | ⟨6, _⟩, ⟨1, _⟩ => -4 | ⟨6, _⟩, ⟨2, _⟩ => -6 | ⟨6, _⟩, ⟨3, _⟩ => -5
  | ⟨6, _⟩, ⟨4, _⟩ => -4 | ⟨6, _⟩, ⟨5, _⟩ => -3 | ⟨6, _⟩, ⟨6, _⟩ => -2 | ⟨6, _⟩, ⟨7, _⟩ => -3
  | ⟨7, _⟩, ⟨0, _⟩ => -5 | ⟨7, _⟩, ⟨1, _⟩ => -10 | ⟨7, _⟩, ⟨2, _⟩ => -15 | ⟨7, _⟩, ⟨3, _⟩ => -12
  | ⟨7, _⟩, ⟨4, _⟩ => -9 | ⟨7, _⟩, ⟨5, _⟩ => -6 | ⟨7, _⟩, ⟨6, _⟩ => -3 | ⟨7, _⟩, ⟨7, _⟩ => -8

/-- Hyperbolic block `U⊕³` of size `6 × 6`. -/
private def hyp3Mat : Fin 6 → Fin 6 → Int :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
       (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
       (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
    else 0

private lemma hyp3_mul_self : ∀ i j : Fin 6, matMul 6 hyp3Mat hyp3Mat i j = matId 6 i j := by
  decide

private lemma negE8_mul_inv : ∀ i j : Fin 8, matMul 8 negE8Mat negE8InvMat i j = matId 8 i j := by
  decide

private lemma negE8_inv_mul : ∀ i j : Fin 8, matMul 8 negE8InvMat negE8Mat i j = matId 8 i j := by
  decide

/-- Exact integer inverse of `k3LatticeMat`. -/
private def k3InvMat : Fin 22 → Fin 22 → Int :=
  fun i j =>
    if i.val < 6 ∧ j.val < 6 then
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
         (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
         (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
      else 0
    else if h1 : 6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14 then
      negE8InvMat ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
    else if h2 : 14 ≤ i.val ∧ 14 ≤ j.val then
      negE8InvMat ⟨i.val - 14, by omega⟩ ⟨j.val - 14, by omega⟩
    else 0

private lemma block22_mul (A B : Fin 22 → Fin 22 → Int)
    (A0 B0 : Fin 6 → Fin 6 → Int) (A1 B1 : Fin 8 → Fin 8 → Int)
    (hA0 : ∀ i j : Fin 6, A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A0 i j)
    (hB0 : ∀ i j : Fin 6, B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = B0 i j)
    (hA1 : ∀ i j : Fin 8, A ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ = A1 i j)
    (hB1 : ∀ i j : Fin 8, B ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ = B1 i j)
    (hA2 : ∀ i j : Fin 8, A ⟨14 + i.val, by omega⟩ ⟨14 + j.val, by omega⟩ = A1 i j)
    (hB2 : ∀ i j : Fin 8, B ⟨14 + i.val, by omega⟩ ⟨14 + j.val, by omega⟩ = B1 i j)
    (hAoff : ∀ i j : Fin 22,
      ¬(i.val < 6 ∧ j.val < 6) →
      ¬(6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14) →
      ¬(14 ≤ i.val ∧ 14 ≤ j.val) → A i j = 0)
    (hBoff : ∀ i j : Fin 22,
      ¬(i.val < 6 ∧ j.val < 6) →
      ¬(6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14) →
      ¬(14 ≤ i.val ∧ 14 ≤ j.val) → B i j = 0)
    (h0 : ∀ i j : Fin 6, matMul 6 A0 B0 i j = matId 6 i j)
    (h1 : ∀ i j : Fin 8, matMul 8 A1 B1 i j = matId 8 i j) :
    matMul 22 A B = matId 22 := by
  funext i j
  unfold matMul
  have hsp : finSum 22 (fun k => A i k * B k j) =
      finSum 6 (fun k : Fin 6 => A i ⟨k.val, by omega⟩ * B ⟨k.val, by omega⟩ j) +
      finSum 8 (fun k : Fin 8 => A i ⟨6 + k.val, by omega⟩ * B ⟨6 + k.val, by omega⟩ j) +
      finSum 8 (fun k : Fin 8 => A i ⟨14 + k.val, by omega⟩ * B ⟨14 + k.val, by omega⟩ j) := by
    have h14 := finSum_split 14 8 (fun k : Fin 22 => A i k * B k j)
    have h6 := finSum_split 6 8 (fun k : Fin 14 => A i ⟨k.val, by omega⟩ * B ⟨k.val, by omega⟩ j)
    rw [h14, h6]
  rw [hsp]
  by_cases hi0 : i.val < 6
  · have hmid : finSum 8 (fun k : Fin 8 => A i ⟨6 + k.val, by omega⟩ * B ⟨6 + k.val, by omega⟩ j) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero 8
      · intro k; rw [hAoff i ⟨6 + k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
    have htop : finSum 8 (fun k : Fin 8 => A i ⟨14 + k.val, by omega⟩ * B ⟨14 + k.val, by omega⟩ j) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero 8
      · intro k; rw [hAoff i ⟨14 + k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
    rw [hmid, htop, add_zero, add_zero]
    by_cases hj0 : j.val < 6
    · rw [finSum_congr (g := fun k : Fin 6 => A0 ⟨i.val, hi0⟩ k * B0 k ⟨j.val, hj0⟩)]
      · have := h0 ⟨i.val, hi0⟩ ⟨j.val, hj0⟩
        unfold matMul matId at this
        unfold matId
        by_cases hij : i = j
        · subst hij; simp at this ⊢; exact this
        · have hne : (⟨i.val, hi0⟩ : Fin 6) ≠ ⟨j.val, hj0⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          simp [hij, hne] at this ⊢; exact this
      · intro k
        have hAi := hA0 ⟨i.val, hi0⟩ k
        have hBj := hB0 k ⟨j.val, hj0⟩
        exact congrArg₂ (· * ·) hAi hBj
    · rw [finSum_congr (g := fun _ => 0)]
      · rw [finSum_zero]
        have hne : i ≠ j := fun h => hj0 (by subst h; exact hi0)
        simp [matId, hne]
      · intro k; rw [hBoff ⟨k.val, by omega⟩ j (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
  · by_cases hi1 : i.val < 14
    · have hbot : finSum 6 (fun k : Fin 6 => A i ⟨k.val, by omega⟩ * B ⟨k.val, by omega⟩ j) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero 6
        · intro k; rw [hAoff i ⟨k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
      have htop : finSum 8 (fun k : Fin 8 => A i ⟨14 + k.val, by omega⟩ * B ⟨14 + k.val, by omega⟩ j) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero 8
        · intro k; rw [hAoff i ⟨14 + k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
      rw [hbot, htop, zero_add, add_zero]
      by_cases hj1 : 6 ≤ j.val ∧ j.val < 14
      · rw [finSum_congr (g := fun k : Fin 8 => A1 ⟨i.val - 6, by omega⟩ k * B1 k ⟨j.val - 6, by omega⟩)]
        · have := h1 ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
          unfold matMul matId at this
          unfold matId
          by_cases hij : i = j
          · subst hij; simp at this ⊢; exact this
          · have hne : (⟨i.val - 6, by omega⟩ : Fin 8) ≠ ⟨j.val - 6, by omega⟩ := by
              intro h; apply hij; apply Fin.ext; have hv : i.val - 6 = j.val - 6 := congrArg Fin.val h; omega
            simp [hij, hne] at this ⊢; exact this
        · intro k
          have hi_eq : (⟨6 + (i.val - 6), by omega⟩ : Fin 22) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨6 + (j.val - 6), by omega⟩ : Fin 22) = j := Fin.ext (by dsimp; omega)
          have hAi : A i ⟨6 + k.val, by omega⟩ = A1 ⟨i.val - 6, by omega⟩ k := by
            have h := hA1 ⟨i.val - 6, by omega⟩ k
            exact (congrArg (fun x => A x ⟨6 + k.val, by omega⟩) hi_eq.symm).trans h
          have hBj : B ⟨6 + k.val, by omega⟩ j = B1 k ⟨j.val - 6, by omega⟩ := by
            have h := hB1 k ⟨j.val - 6, by omega⟩
            exact (congrArg (fun x => B ⟨6 + k.val, by omega⟩ x) hj_eq.symm).trans h
          rw [hAi, hBj]
      · rw [finSum_congr (g := fun _ => 0)]
        · rw [finSum_zero]
          have hne : i ≠ j := fun h => hj1 (by subst h; omega)
          simp [matId, hne]
        · intro k; rw [hBoff ⟨6 + k.val, by omega⟩ j (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
    · have hbot : finSum 6 (fun k : Fin 6 => A i ⟨k.val, by omega⟩ * B ⟨k.val, by omega⟩ j) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero 6
        · intro k; rw [hAoff i ⟨k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
      have hmid : finSum 8 (fun k : Fin 8 => A i ⟨6 + k.val, by omega⟩ * B ⟨6 + k.val, by omega⟩ j) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero 8
        · intro k; rw [hAoff i ⟨6 + k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
      rw [hbot, hmid, zero_add, zero_add]
      by_cases hj2 : 14 ≤ j.val
      · rw [finSum_congr (g := fun k : Fin 8 => A1 ⟨i.val - 14, by omega⟩ k * B1 k ⟨j.val - 14, by omega⟩)]
        · have := h1 ⟨i.val - 14, by omega⟩ ⟨j.val - 14, by omega⟩
          unfold matMul matId at this
          unfold matId
          by_cases hij : i = j
          · subst hij; simp at this ⊢; exact this
          · have hne : (⟨i.val - 14, by omega⟩ : Fin 8) ≠ ⟨j.val - 14, by omega⟩ := by
              intro h; apply hij; apply Fin.ext; have hv : i.val - 14 = j.val - 14 := congrArg Fin.val h; omega
            simp [hij, hne] at this ⊢; exact this
        · intro k
          have hi_eq : (⟨14 + (i.val - 14), by omega⟩ : Fin 22) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨14 + (j.val - 14), by omega⟩ : Fin 22) = j := Fin.ext (by dsimp; omega)
          have hAi : A i ⟨14 + k.val, by omega⟩ = A1 ⟨i.val - 14, by omega⟩ k := by
            have h := hA2 ⟨i.val - 14, by omega⟩ k
            exact (congrArg (fun x => A x ⟨14 + k.val, by omega⟩) hi_eq.symm).trans h
          have hBj : B ⟨14 + k.val, by omega⟩ j = B1 k ⟨j.val - 14, by omega⟩ := by
            have h := hB2 k ⟨j.val - 14, by omega⟩
            exact (congrArg (fun x => B ⟨14 + k.val, by omega⟩ x) hj_eq.symm).trans h
          rw [hAi, hBj]
      · rw [finSum_congr (g := fun _ => 0)]
        · rw [finSum_zero]
          have hne : i ≠ j := fun h => hj2 (by subst h; omega)
          simp [matId, hne]
        · intro k; rw [hBoff ⟨14 + k.val, by omega⟩ j (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring

/-- Primitive isometric embedding of `M₀` into `U⊕³ ⊂ Λ_K3`. -/
private def k3Cols : Fin 4 → Fin 22 → Int
  | ⟨0, _⟩, r => if r.val = 0 then 1 else 0
  | ⟨1, _⟩, r => if r.val = 1 ∨ r.val = 2 then 1 else 0
  | ⟨2, _⟩, r => if r.val = 1 ∨ r.val = 4 then 1 else if r.val = 3 then 2 else 0
  | ⟨3, _⟩, r => if r.val = 1 then 1 else if r.val = 3 ∨ r.val = 5 then 2 else 0

private lemma k3_realization :
    IsSymmetric 22 k3LatticeMat ∧
    IsEvenLattice 22 k3LatticeMat ∧
    IsUnimodular 22 k3LatticeMat ∧
    ∃ cols : Fin 4 → Fin 22 → Int,
      IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat cols := by
  have hsym : IsSymmetric 22 k3LatticeMat := by
    intro i j; revert i j; decide
  have heven : IsEvenLattice 22 k3LatticeMat :=
    isEvenLattice_of_symm_even_diag hsym (by decide)
  have hK0 : ∀ i j : Fin 6, k3LatticeMat ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = hyp3Mat i j := by
    intro i j; simp [k3LatticeMat, hyp3Mat, i.isLt, j.isLt]
  have hI0 : ∀ i j : Fin 6, k3InvMat ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = hyp3Mat i j := by
    intro i j; simp [k3InvMat, hyp3Mat, i.isLt, j.isLt]
  have hK1 : ∀ i j : Fin 8, k3LatticeMat ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ = negE8Mat i j := by
    intro i j
    have hi : ¬(6 + i.val < 6) := by omega
    have h1 : 6 ≤ 6 + i.val ∧ 6 + i.val < 14 ∧ 6 ≤ 6 + j.val ∧ 6 + j.val < 14 := by omega
    simp [k3LatticeMat, hi, h1]
  have hI1 : ∀ i j : Fin 8, k3InvMat ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ = negE8InvMat i j := by
    intro i j
    have hi : ¬(6 + i.val < 6) := by omega
    have h1 : 6 ≤ 6 + i.val ∧ 6 + i.val < 14 ∧ 6 ≤ 6 + j.val ∧ 6 + j.val < 14 := by omega
    simp [k3InvMat, hi, h1]
  have hK2 : ∀ i j : Fin 8, k3LatticeMat ⟨14 + i.val, by omega⟩ ⟨14 + j.val, by omega⟩ = negE8Mat i j := by
    intro i j
    have hi : ¬(14 + i.val < 6) := by omega
    have h2 : 14 ≤ 14 + i.val ∧ 14 ≤ 14 + j.val := by omega
    simp [k3LatticeMat, hi, h2]
  have hI2 : ∀ i j : Fin 8, k3InvMat ⟨14 + i.val, by omega⟩ ⟨14 + j.val, by omega⟩ = negE8InvMat i j := by
    intro i j
    have hi : ¬(14 + i.val < 6) := by omega
    have h2 : 14 ≤ 14 + i.val ∧ 14 ≤ 14 + j.val := by omega
    simp [k3InvMat, hi, h2]
  have hKoff : ∀ i j : Fin 22,
      ¬(i.val < 6 ∧ j.val < 6) →
      ¬(6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14) →
      ¬(14 ≤ i.val ∧ 14 ≤ j.val) → k3LatticeMat i j = 0 := by
    intro i j h0 h1 h2; simp [k3LatticeMat, h0, h1, h2]
  have hIoff : ∀ i j : Fin 22,
      ¬(i.val < 6 ∧ j.val < 6) →
      ¬(6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14) →
      ¬(14 ≤ i.val ∧ 14 ≤ j.val) → k3InvMat i j = 0 := by
    intro i j h0 h1 h2; simp [k3InvMat, h0, h1, h2]
  have hunim : IsUnimodular 22 k3LatticeMat :=
    ⟨k3InvMat,
      block22_mul k3LatticeMat k3InvMat hyp3Mat hyp3Mat negE8Mat negE8InvMat
        hK0 hI0 hK1 hI1 hK2 hI2 hKoff hIoff hyp3_mul_self negE8_mul_inv,
      block22_mul k3InvMat k3LatticeMat hyp3Mat hyp3Mat negE8InvMat negE8Mat
        hI0 hK0 hI1 hK1 hI2 hK2 hIoff hKoff hyp3_mul_self negE8_inv_mul⟩
  refine ⟨hsym, heven, hunim, k3Cols, by decide, ?_⟩
  intro k v _ hdiv i
  have hv0 : k ∣ v 0 := by
    have h := hdiv ⟨0, by decide⟩
    have heq : finSum 4 (fun j => v j * k3Cols j ⟨0, by decide⟩) = v 0 := by
      rw [finSum4]
      change v 0 * 1 + v 1 * 0 + v 2 * 0 + v 3 * 0 = v 0
      ring
    rwa [heq] at h
  have hv1 : k ∣ v 1 := by
    have h := hdiv ⟨2, by decide⟩
    have heq : finSum 4 (fun j => v j * k3Cols j ⟨2, by decide⟩) = v 1 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 1 + v 2 * 0 + v 3 * 0 = v 1
      ring
    rwa [heq] at h
  have hv2 : k ∣ v 2 := by
    have h := hdiv ⟨4, by decide⟩
    have heq : finSum 4 (fun j => v j * k3Cols j ⟨4, by decide⟩) = v 2 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 0 + v 2 * 1 + v 3 * 0 = v 2
      ring
    rwa [heq] at h
  have hr1 : k ∣ v 1 + v 2 + v 3 := by
    have h := hdiv ⟨1, by decide⟩
    have heq : finSum 4 (fun j => v j * k3Cols j ⟨1, by decide⟩) = v 1 + v 2 + v 3 := by
      rw [finSum4]
      change v 0 * 0 + v 1 * 1 + v 2 * 1 + v 3 * 1 = v 1 + v 2 + v 3
      ring
    rwa [heq] at h
  have hv3 : k ∣ v 3 := by
    rcases hr1 with ⟨q0, hq0⟩
    rcases hv1 with ⟨q1, hq1⟩
    rcases hv2 with ⟨q2, hq2⟩
    refine ⟨q0 - q1 - q2, ?_⟩
    have hsum : v 3 = (v 1 + v 2 + v 3) - v 1 - v 2 := by ring
    rw [hsum, hq0, hq1, hq2]
    ring
  match i with
  | ⟨0, _⟩ => exact hv0
  | ⟨1, _⟩ => exact hv1
  | ⟨2, _⟩ => exact hv2
  | ⟨3, _⟩ => exact hv3

private lemma matMul_id_left {n : Nat} (A : Fin n → Fin n → Int) :
    matMul n (matId n) A = A := by
  funext i j
  unfold matMul matId
  rw [finSum_congr (g := fun k => if i = k then A i j else 0)]
  · exact finSum_single_symm i (A i j)
  · intro k
    by_cases h : i = k
    · subst h; simp
    · simp [h]

private lemma matMul_id_right {n : Nat} (A : Fin n → Fin n → Int) :
    matMul n A (matId n) = A := by
  funext i j
  unfold matMul matId
  rw [finSum_congr (g := fun k => if k = j then A i j else 0)]
  · exact finSum_single j (A i j)
  · intro k
    by_cases h : k = j
    · subst h; simp
    · simp [h]

private lemma blP2Mat_props (r : Nat) :
    IsSymmetric (r + 1) (blP2Mat r) ∧
    IsUnimodular (r + 1) (blP2Mat r) ∧
    HasHodgeSignature (r + 1) (blP2Mat r) := by
  have hsym : IsSymmetric (r + 1) (blP2Mat r) := by
    intro i j
    unfold blP2Mat
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun h'' => h h''.symm
      simp [h, h']
  have hsq : matMul (r + 1) (blP2Mat r) (blP2Mat r) = matId (r + 1) := by
    funext i j
    unfold matMul blP2Mat matId
    by_cases hij : i = j
    · subst hij
      rw [finSum_congr (g := fun k => if i = k then 1 else 0)]
      · simpa using finSum_single_symm i 1
      · intro k
        by_cases hik : i = k
        · subst hik
          by_cases hi0 : i.val = 0 <;> simp [hi0]
        · simp [hik]
    · rw [finSum_congr (g := fun _ => 0)]
      · simp [hij, finSum_zero]
      · intro k
        by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hik]
  have hunim : IsUnimodular (r + 1) (blP2Mat r) := ⟨blP2Mat r, hsq, hsq⟩
  have hsig : HasHodgeSignature (r + 1) (blP2Mat r) := by
    refine ⟨matId (r + 1), matId (r + 1), 1, fun i => if i.val = 0 then 1 else -1,
      by decide, ?_, ?_, ?_, ?_⟩
    · funext i j; rw [matMul_id_left]; simp [matScale]
    · funext i j; rw [matMul_id_left]; simp [matScale]
    · have htr : matTranspose (r + 1) (matId (r + 1)) = matId (r + 1) := by
        funext i j; unfold matTranspose matId
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := fun h'' => h h''.symm
          simp [h, h']
      rw [htr, matMul_id_left, matMul_id_right]
      funext i j
      simp [blP2Mat, matDiag]
    · intro i
      by_cases hi : i.val = 0 <;> simp [hi]
  exact ⟨hsym, hunim, hsig⟩

theorem solution :
    (IsSymmetric 4 targetMat ∧
      IsEvenLattice 4 targetMat ∧
      det4 targetMat = -12 ∧
      ¬ IsUnimodular 4 targetMat ∧
      HasHodgeSignature 4 targetMat ∧
      (let e : Fin 4 → Int := fun _ => 1
       0 < quadForm 4 targetMat e ∧
       ∀ v : Fin 4 → Int, bilinForm 4 targetMat e v = 0 →
         (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0)) ∧
    (∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blQuadMat 6) (cols i) +
          bilinForm 8 (blQuadMat 6) (cols i) (blQuadCanonical 6) = -2 ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling1 6) ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling2 6)) ∧
    (∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blP2Mat 7) (cols i) +
          bilinForm 8 (blP2Mat 7) (cols i) (blP2Canonical 7) = -2 ∧
        0 < bilinForm 8 (blP2Mat 7) (cols i) (blP2Hyperplane 7)) ∧
    (IsSymmetric 22 k3LatticeMat ∧
      IsEvenLattice 22 k3LatticeMat ∧
      IsUnimodular 22 k3LatticeMat ∧
      ∃ cols : Fin 4 → Fin 22 → Int,
        IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat cols) ∧
    ((∀ M : Fin 4 → Fin 4 → Int, IsUnimodular 4 M → det4 M = 1 ∨ det4 M = -1) ∧
      ∀ r : Nat,
        IsSymmetric (r + 1) (blP2Mat r) ∧
        IsUnimodular (r + 1) (blP2Mat r) ∧
        HasHodgeSignature (r + 1) (blP2Mat r)) := by
  have hsym4 : IsSymmetric 4 targetMat := by
    intro i j; revert i j; decide
  exact ⟨
    ⟨hsym4,
     isEvenLattice_of_symm_even_diag hsym4 (by decide),
     det4_targetMat,
     not_unimodular_targetMat,
     hodge_sig_targetMat,
     targetMat_orth_neg_def⟩,
    blQuad_realization,
    blP2_realization,
    k3_realization,
    ⟨det4_of_unimodular, blP2Mat_props⟩
  ⟩

end OMA.P_mo_470476

theorem OMA.solution : type_of% @OMA.S_mo_470476.main := OMA.P_mo_470476.solution
