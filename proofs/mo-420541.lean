import OMAStatements.S_mo_420541

open OMA.S_mo_420541

namespace OMA.P_mo_420541

-- ============================================================================
-- Section 1: Finite Sums, Matrix Algebra, and Part 1 (Inclusion, s-Step, Borel)
-- ============================================================================

section MatrixSection

variable {R : Type} [CommRing R]

private theorem finSum_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold finSum
      rw [ih, add_zero]

private theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold finSum
      rw [ih (fun i => h ⟨i.val, by omega⟩), h ⟨n, by omega⟩]

private theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
      unfold finSum
      rw [ih]
      have hrearr : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := by
        intro a b c d
        calc (a + b) + (c + d) = a + (b + (c + d)) := add_assoc _ _ _
          _ = a + ((b + c) + d) := by rw [add_assoc b c d]
          _ = a + ((c + b) + d) := by rw [add_comm b c]
          _ = a + (c + (b + d)) := by rw [add_assoc c b d]
          _ = (a + c) + (b + d) := (add_assoc _ _ _).symm
      exact hrearr _ _ _ _

private theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
      unfold finSum
      rw [ih, mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih =>
      unfold finSum
      rw [ih, add_mul]

private theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
      change finSum m (fun i => finSum n (fun j => f ⟨i.val, by omega⟩ j)) +
          finSum n (fun j => f ⟨m, by omega⟩ j) =
        finSum n (fun j => finSum m (fun i => f ⟨i.val, by omega⟩ j) + f ⟨m, by omega⟩ j)
      rw [ih, ← finSum_add]

private theorem finSum_eq_single {n : Nat} (f : Fin n → R) (k : Fin n)
    (h0 : ∀ i : Fin n, i ≠ k → f i = 0) :
    finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      unfold finSum
      by_cases hkn : k.val = n
      · have hkeq : k = ⟨n, by omega⟩ := Fin.ext hkn
        have hrest : finSum n (fun i : Fin n => f ⟨i.val, by omega⟩) = 0 := by
          rw [← finSum_zero n]
          apply finSum_congr
          intro i
          apply h0
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        rw [hrest, zero_add, hkeq]
      · have hklt : k.val < n := by omega
        have hlast : f ⟨n, by omega⟩ = 0 := by
          apply h0
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        rw [hlast, add_zero]
        have hih := ih (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k.val, hklt⟩ (by
          intro i hi
          apply h0
          intro heq
          apply hi
          apply Fin.ext
          dsimp only
          exact congrArg Fin.val heq)
        exact hih

private theorem matVec_zero_vec {n : Nat} (A : Fin n → Fin n → R) (v : Fin n → R)
    (hv : ∀ i, v i = 0) (i : Fin n) : matVec A v i = 0 := by
  unfold matVec
  rw [← finSum_zero n]
  apply finSum_congr
  intro j
  rw [hv j, mul_zero]

private theorem matVec_matId {n : Nat} (v : Fin n → R) (i : Fin n) :
    matVec (matId R n) v i = v i := by
  unfold matVec matId
  rw [finSum_eq_single _ i]
  · rw [if_pos rfl, one_mul]
  · intro j hne
    rw [if_neg (Ne.symm hne), zero_mul]

private theorem matVec_matMul {n : Nat} (A B : Fin n → Fin n → R) (v : Fin n → R) (i : Fin n) :
    matVec (matMul A B) v i = matVec A (matVec B v) i := by
  unfold matVec matMul
  have h1 : finSum n (fun k => finSum n (fun j => A i j * B j k) * v k) =
      finSum n (fun k => finSum n (fun j => A i j * (B j k * v k))) := by
    apply finSum_congr
    intro k
    rw [← finSum_mul_right]
    apply finSum_congr
    intro j
    exact mul_assoc _ _ _
  rw [h1, finSum_swap]
  apply finSum_congr
  intro j
  exact finSum_mul_left (A i j) (fun k => B j k * v k)

private theorem matVec_matPow_succ {n : Nat} (A : Fin n → Fin n → R) (m : Nat) (v : Fin n → R) (i : Fin n) :
    matVec (matPow A (m + 1)) v i = matVec (matPow A m) (matVec A v) i :=
  matVec_matMul (matPow A m) A v i

private theorem matVec_matPow_comm {n : Nat} (A : Fin n → Fin n → R) (m : Nat) (v : Fin n → R) :
    matVec (matPow A (m + 1)) v = matVec A (matVec (matPow A m) v) := by
  induction m generalizing v with
  | zero =>
      funext i
      rw [matVec_matPow_succ A 0 v i]
      change matVec (matId R n) (matVec A v) i = matVec A (matVec (matId R n) v) i
      rw [matVec_matId (matVec A v) i, funext (matVec_matId v)]
  | succ m ihm =>
      funext i
      rw [matVec_matPow_succ A (m + 1) v i]
      have h1' := congrFun (ihm (matVec A v)) i
      rw [h1']
      rw [← funext (matVec_matPow_succ A m v)]

private theorem part1a_inclusion {n s : Nat} (N : Fin n → Fin n → R)
    (V : Fin (s + 1) → (Fin n → R) → Prop)
    (hflag : IsPartialFlag V) (h1 : InFlagFiber1 N V) :
    InFlagFiber2 N V := by
  intro k v hv
  rcases k with ⟨kv, hlt⟩
  cases kv with
  | zero =>
      have hv0 : ∀ i, v i = 0 := (hflag.1 v).mp hv
      exact (hflag.1 (matVec N v)).mpr (matVec_zero_vec N v hv0)
  | succ j =>
      have hstep := h1 ⟨j, by omega⟩ v hv
      exact hflag.2.2 ⟨j, by omega⟩ (matVec N v) hstep

private theorem part1b_s_step_obstruction {n s : Nat} (N : Fin n → Fin n → R)
    (V : Fin (s + 1) → (Fin n → R) → Prop)
    (hflag : IsPartialFlag V) (h1 : InFlagFiber1 N V) :
    ∀ v i, matVec (matPow N s) v i = 0 := by
  have hstep : ∀ (m : Nat) (hm : m ≤ s) (v : Fin n → R),
      V ⟨s - m, by omega⟩ (matVec (matPow N m) v) := by
    intro m
    induction m with
    | zero =>
        intro _ v
        have hveq : matVec (matPow N 0) v = v := funext (matVec_matId v)
        rw [hveq]
        have hidx : (⟨s - 0, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact hflag.2.1 v
    | succ m ih =>
        intro hm v
        have hprev : V ⟨s - m, by omega⟩ (matVec (matPow N m) v) := ih (by omega) v
        rw [matVec_matPow_comm N m v]
        have hidx : (⟨s - m, by omega⟩ : Fin (s + 1)) = ⟨(s - (m + 1)) + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hprev
        exact h1 ⟨s - (m + 1), by omega⟩ (matVec (matPow N m) v) hprev
  intro v
  have h0 := hstep s (Nat.le_refl s) v
  have hidx : (⟨s - s, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx] at h0
  exact (hflag.1 (matVec (matPow N s) v)).mp h0

private theorem matPow_upperTri_and_diag {n : Nat} (N : Fin n → Fin n → R)
    (hup : IsUpperTri N) (m : Nat) :
    IsUpperTri (matPow N m) ∧ ∀ i : Fin n, matPow N m i i = N i i ^ m := by
  induction m with
  | zero =>
      constructor
      · intro i j hlt
        unfold matPow matId
        rw [if_neg (fun heq => by have := congrArg Fin.val heq; omega)]
      · intro i
        unfold matPow matId
        rw [if_pos rfl, pow_zero]
  | succ m ih =>
      constructor
      · intro i j hlt
        unfold matPow matMul
        rw [← finSum_zero n]
        apply finSum_congr
        intro r
        by_cases hri : r.val < i.val
        · rw [ih.1 i r hri, zero_mul]
        · rw [hup r j (by omega), mul_zero]
      · intro i
        unfold matPow matMul
        rw [finSum_eq_single _ i, ih.2 i, pow_succ]
        intro r hne
        by_cases hri : r.val < i.val
        · rw [ih.1 i r hri, zero_mul]
        · have hir : i.val < r.val := by
            have : r.val ≠ i.val := fun h => hne (Fin.ext h)
            omega
          rw [hup r i hir, mul_zero]

private theorem pow_eq_zero_imp_zero (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (h10 : (1 : R) ≠ 0) {a : R} {m : Nat} (hm : a ^ m = 0) : a = 0 := by
  induction m with
  | zero =>
      rw [pow_zero] at hm
      exact absurd hm h10
  | succ m ih =>
      rw [pow_succ] at hm
      rcases hdom (a ^ m) a hm with h1 | h2
      · exact ih h1
      · exact h2

private theorem part1c_borel_coincidence (h10 : (1 : R) ≠ 0)
    (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (n m : Nat) (N : Fin n → Fin n → R)
    (hup : IsUpperTri N) (hnil : ∀ i j, matPow N m i j = 0) :
    IsStrictlyUpperTri N := by
  intro i j hle
  by_cases hlt : j.val < i.val
  · exact hup i j hlt
  · have heq : j = i := Fin.ext (by omega)
    subst heq
    have hdiag := (matPow_upperTri_and_diag N hup m).2 j
    rw [hnil j j] at hdiag
    exact pow_eq_zero_imp_zero hdom h10 hdiag.symm

-- ============================================================================
-- Section 2: Part 2 — Maximal Parabolic P_{(k, n-k)} & Regular Jordan Block
-- ============================================================================

private theorem matVec_jordanBlock {n : Nat} (v : Fin n → R) (i : Fin n) :
    matVec (jordanBlock R n) v i =
      if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 := by
  unfold matVec jordanBlock
  by_cases h : i.val + 1 < n
  · rw [dif_pos h, finSum_eq_single _ ⟨i.val + 1, h⟩]
    · dsimp only; rw [if_pos rfl, one_mul]
    · intro j hne
      have hnv : i.val + 1 ≠ j.val := fun heq => hne (Fin.ext heq.symm)
      rw [if_neg hnv, zero_mul]
  · rw [dif_neg h]
    trans (finSum n (fun _ => (0 : R)))
    · apply finSum_congr
      intro j
      have hnv : i.val + 1 ≠ j.val := by omega
      rw [if_neg hnv, zero_mul]
    · exact finSum_zero n

private theorem part2a_max_parabolic {n : Nat} (N : Fin n → Fin n → R)
    (W : (Fin n → R) → Prop) :
    InFlagFiber1 N (maxParabolicFlag W) ↔
      ((∀ v, W v → ∀ i, matVec N v i = 0) ∧ (∀ w, W (matVec N w))) := by
  constructor
  · intro h
    refine ⟨fun v hv => h ⟨0, by omega⟩ v hv, fun w => h ⟨1, by omega⟩ w trivial⟩
  · rintro ⟨hker, him⟩ k v hv
    rcases k with ⟨kv, hlt⟩
    match kv, hlt with
    | 0, _ => exact hker v hv
    | 1, _ => exact him v

private theorem part2b_jordan_separation (h10 : (1 : R) ≠ 0) (n k : Nat) (hn : 3 ≤ n) :
    (∀ W : (Fin n → R) → Prop, ¬ InFlagFiber1 (jordanBlock R n) (maxParabolicFlag W)) ∧
    InFlagFiber2 (jordanBlock R n) (maxParabolicFlag (stdSubspace n k)) := by
  constructor
  · intro W hW
    have ⟨hker, him⟩ := (part2a_max_parabolic (jordanBlock R n) W).mp hW
    let e2 : Fin n → R := fun j => if j.val = 2 then 1 else 0
    have h1 : W (matVec (jordanBlock R n) e2) := him e2
    have h0 := hker (matVec (jordanBlock R n) e2) h1 ⟨0, by omega⟩
    rw [matVec_jordanBlock, dif_pos (by dsimp only; omega), matVec_jordanBlock, dif_pos (by dsimp only; omega)] at h0
    dsimp only [e2] at h0
    rw [if_pos rfl] at h0
    exact h10 h0
  · intro m v hv
    rcases m with ⟨mv, hlt⟩
    match mv, hlt with
    | 0, _ =>
        intro i
        exact matVec_zero_vec (jordanBlock R n) v hv i
    | 1, _ =>
        intro i hi
        rw [matVec_jordanBlock]
        by_cases h : i.val + 1 < n
        · rw [dif_pos h]
          exact hv ⟨i.val + 1, h⟩ (by dsimp only; omega)
        · rw [dif_neg h]
    | 2, _ => trivial

end MatrixSection

-- ============================================================================
-- Section 3: Part 3 — q-Binomials & Exact F_q-Point Counts on GL_3(F_q) / P_{(1,2)}
-- ============================================================================

private theorem qBinom_3_1 (q : Nat) : qBinom q 3 1 = q * q + q + 1 := by
  unfold qBinom; unfold qBinom; unfold qBinom; unfold qBinom
  simp only [Nat.pow_one, Nat.mul_zero, Nat.zero_add]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private theorem qBinom_2_1 (q : Nat) : qBinom q 2 1 = q + 1 := by
  unfold qBinom; unfold qBinom; unfold qBinom
  simp only [Nat.pow_one, Nat.mul_zero, Nat.zero_add, Nat.mul_one]

private theorem qBinom_1_0 (q : Nat) : qBinom q 1 0 = 1 := rfl

private def finRangeAux : (n k : Nat) → k ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, k + 1, hk => ⟨k, by omega⟩ :: finRangeAux n k (by omega)

private theorem finRangeAux_length (n k : Nat) (hk : k ≤ n) :
    (finRangeAux n k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold finRangeAux
      rw [List.length_cons, ih (by omega)]

private theorem mem_finRangeAux_iff (n k : Nat) (hk : k ≤ n) (x : Fin n) :
    x ∈ finRangeAux n k hk ↔ x.val < k := by
  induction k with
  | zero =>
      unfold finRangeAux
      constructor
      · intro h; cases h
      · intro h; omega
  | succ k ih =>
      unfold finRangeAux
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hm
        · dsimp only; omega
        · have := (ih (by omega)).mp hm; omega
      · intro hlt
        by_cases heq : x.val = k
        · have hx : x = ⟨k, by omega⟩ := Fin.ext heq
          rw [hx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((ih (by omega)).mpr (by omega))

private theorem finRangeAux_pairwise (n k : Nat) (hk : k ≤ n) :
    (finRangeAux n k hk).Pairwise (· ≠ ·) := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
      unfold finRangeAux
      refine List.Pairwise.cons ?_ (ih (by omega))
      intro y hy heq
      have hlt := (mem_finRangeAux_iff n k (by omega) y).mp hy
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega

private def finRangeList (n : Nat) : List (Fin n) :=
  finRangeAux n n (Nat.le_refl n)

private theorem finRangeList_length (n : Nat) : (finRangeList n).length = n :=
  finRangeAux_length n n (Nat.le_refl n)

private theorem mem_finRangeList (n : Nat) (x : Fin n) : x ∈ finRangeList n :=
  (mem_finRangeAux_iff n n (Nat.le_refl n) x).mpr x.isLt

private theorem finRangeList_pairwise (n : Nat) : (finRangeList n).Pairwise (· ≠ ·) :=
  finRangeAux_pairwise n n (Nat.le_refl n)

private theorem pairwise_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {L : List α} (hP : L.Pairwise (· ≠ ·)) : (L.map f).Pairwise (· ≠ ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      cases hP with
      | cons hhead htail =>
          rw [List.map_cons]
          refine List.Pairwise.cons ?_ (ih htail)
          intro y hy heq
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact hhead z hz (hf x z heq)

private theorem pairwise_append {α : Type} {L₁ L₂ : List α}
    (h₁ : L₁.Pairwise (· ≠ ·)) (h₂ : L₂.Pairwise (· ≠ ·))
    (hdisj : ∀ x ∈ L₁, ∀ y ∈ L₂, x ≠ y) :
    (L₁ ++ L₂).Pairwise (· ≠ ·) := by
  induction L₁ with
  | nil => exact h₂
  | cons x xs ih =>
      cases h₁ with
      | cons hhead htail =>
          rw [List.cons_append]
          refine List.Pairwise.cons ?_ (ih htail (fun a ha b hb => hdisj a (List.mem_cons_of_mem x ha) b hb))
          intro y hy
          rcases List.mem_append.mp hy with hy1 | hy2
          · exact hhead y hy1
          · exact hdisj x List.mem_cons_self y hy2

private theorem flatMap_length_const {α β : Type} (L : List α) (f : α → List β) (m : Nat)
    (hm : ∀ x ∈ L, (f x).length = m) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, hm x List.mem_cons_self,
          ih (fun y hy => hm y (List.mem_cons_of_mem x hy)), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem pairwise_flatMap {α β : Type} {L : List α} {f : α → List β}
    (hL : L.Pairwise (· ≠ ·))
    (hf : ∀ x ∈ L, (f x).Pairwise (· ≠ ·))
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ u ∈ f x, ∀ v ∈ f y, u ≠ v) :
    (L.flatMap f).Pairwise (· ≠ ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      cases hL with
      | cons hhead htail =>
          rw [List.flatMap_cons]
          refine pairwise_append (hf x List.mem_cons_self)
            (ih htail (fun y hy => hf y (List.mem_cons_of_mem x hy))
              (fun a ha b hb => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))) ?_
          intro u hu v hv
          rcases List.mem_flatMap.mp hv with ⟨y, hy, hvy⟩
          exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) (hhead y hy) u hu v hvy

private theorem field_mul_eq_zero_right {R : Type} [CommRing R] (hf : IsFieldRing R)
    {c a : R} (h : c * a = 0) : c = 0 ∨ a = 0 := by
  rcases hf.2 c with rfl | ⟨y, hy⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    calc a = 1 * a := (one_mul a).symm
      _ = (c * y) * a := by rw [hy]
      _ = y * (c * a) := by rw [mul_comm c y, mul_assoc]
      _ = y * 0 := by rw [h]
      _ = 0 := mul_zero y

private def mkVec3 {R : Type} (a b c : R) : Fin 3 → R :=
  fun i =>
    match i.val with
    | 0 => a
    | 1 => b
    | _ => c

private theorem mkVec3_eta {R : Type} (v : Fin 3 → R) :
    v = mkVec3 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := by
  funext i
  rcases i with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem mkVec3_inj {R : Type} {a₁ b₁ c₁ a₂ b₂ c₂ : R}
    (h : mkVec3 a₁ b₁ c₁ = mkVec3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrFun h ⟨0, by omega⟩; exact h0
  · have h1 := congrFun h ⟨1, by omega⟩; exact h1
  · have h2 := congrFun h ⟨2, by omega⟩; exact h2

section GL3Section

variable {q : Nat} [CommRing (Fin q)]

private theorem matVec_zeroMat3 (v : Fin 3 → Fin q) (i : Fin 3) :
    matVec (zeroMat3 (Fin q)) v i = 0 := by
  unfold matVec zeroMat3
  trans (finSum 3 (fun _ => (0 : Fin q)))
  · apply finSum_congr; intro j; exact zero_mul _
  · exact finSum_zero 3

private theorem matVec_elemE01 (v : Fin 3 → Fin q) (i : Fin 3) :
    matVec (elemE01 (Fin q)) v i =
      if i.val = 0 then v ⟨1, by omega⟩ else 0 := by
  unfold matVec elemE01
  by_cases hi : i.val = 0
  · rw [if_pos hi, finSum_eq_single _ ⟨1, by omega⟩]
    · dsimp only; rw [if_pos ⟨hi, rfl⟩, one_mul]
    · intro j hne
      have hj : j.val ≠ 1 := fun h => hne (Fin.ext h)
      rw [if_neg (fun hp => hj hp.2), zero_mul]
  · rw [if_neg hi]
    trans (finSum 3 (fun _ => (0 : Fin q)))
    · apply finSum_congr
      intro j
      rw [if_neg (fun hp => hi hp.1), zero_mul]
    · exact finSum_zero 3

private theorem matVec_jordan3 (v : Fin 3 → Fin q) (i : Fin 3) :
    matVec (jordanBlock (Fin q) 3) v i =
      match i.val with
      | 0 => v ⟨1, by omega⟩
      | 1 => v ⟨2, by omega⟩
      | _ => 0 := by
  rw [matVec_jordanBlock]
  rcases i with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => rw [dif_pos (by dsimp only; omega)]; rfl
  | 1, _ => rw [dif_pos (by dsimp only; omega)]; rfl
  | 2, _ => rw [dif_neg (by dsimp only; omega)]; rfl

private theorem exactCount_allNormLines3 (h10 : (1 : Fin q) ≠ 0) :
    ExactLineCount (fun _ : Fin 3 → Fin q => True) (qBinom q 3 1) := by
  let L₁ : List (Fin 3 → Fin q) :=
    (finRangeList q).flatMap fun b => (finRangeList q).map fun c => mkVec3 1 b c
  let L₂ : List (Fin 3 → Fin q) :=
    (finRangeList q).map fun c => mkVec3 0 1 c
  let L₃ : List (Fin 3 → Fin q) := [mkVec3 0 0 1]
  refine ⟨L₁ ++ L₂ ++ L₃, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, qBinom_3_1]
    have hL₁ : L₁.length = q * q := by
      rw [flatMap_length_const (finRangeList q) _ q (fun _ _ => by rw [List.length_map, finRangeList_length]),
          finRangeList_length]
    have hL₂ : L₂.length = q := by rw [List.length_map, finRangeList_length]
    rw [hL₁, hL₂]; rfl
  · have hP₁ : L₁.Pairwise (· ≠ ·) := by
      apply pairwise_flatMap (finRangeList_pairwise q)
      · intro b _
        exact pairwise_map_inj (fun c₁ c₂ heq => (mkVec3_inj heq).2.2) (finRangeList_pairwise q)
      · intro b₁ _ b₂ _ hne u hu v hv heq
        rcases List.mem_map.mp hu with ⟨c₁, _, rfl⟩
        rcases List.mem_map.mp hv with ⟨c₂, _, rfl⟩
        exact hne (mkVec3_inj heq).2.1
    have hP₂ : L₂.Pairwise (· ≠ ·) :=
      pairwise_map_inj (fun c₁ c₂ heq => (mkVec3_inj heq).2.2) (finRangeList_pairwise q)
    have hP₃ : L₃.Pairwise (· ≠ ·) := List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
    have h12 : ∀ x ∈ L₁, ∀ y ∈ L₂, x ≠ y := by
      intro x hx y hy heq
      rcases List.mem_flatMap.mp hx with ⟨b, _, hxb⟩
      rcases List.mem_map.mp hxb with ⟨c₁, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨c₂, _, rfl⟩
      exact h10 (mkVec3_inj heq).1
    have h123 : ∀ x ∈ L₁ ++ L₂, ∀ y ∈ L₃, x ≠ y := by
      intro x hx y hy heq
      have hy' : y = mkVec3 0 0 1 := List.mem_singleton.mp hy
      subst hy'
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_flatMap.mp hx1 with ⟨b, _, hxb⟩
        rcases List.mem_map.mp hxb with ⟨c₁, _, rfl⟩
        exact h10 (mkVec3_inj heq).1
      · rcases List.mem_map.mp hx2 with ⟨c₁, _, rfl⟩
        exact h10 (mkVec3_inj heq).2.1
    exact pairwise_append (pairwise_append hP₁ hP₂ h12) hP₃ h123
  · intro v
    constructor
    · intro hv
      refine ⟨?_, trivial⟩
      rcases List.mem_append.mp hv with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · rcases List.mem_flatMap.mp hv1 with ⟨b, _, hvb⟩
          rcases List.mem_map.mp hvb with ⟨c, _, rfl⟩
          exact Or.inl rfl
        · rcases List.mem_map.mp hv2 with ⟨c, _, rfl⟩
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have hveq : v = mkVec3 0 0 1 := List.mem_singleton.mp hv3
        subst hveq
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · rintro ⟨hnorm, _⟩
      rw [mkVec3_eta v]
      rcases hnorm with h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
      · rw [h0]
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨v ⟨1, by omega⟩, mem_finRangeList q _,
          List.mem_map.mpr ⟨v ⟨2, by omega⟩, mem_finRangeList q _, rfl⟩⟩
      · rw [h0, h1]
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨v ⟨2, by omega⟩, mem_finRangeList q _, rfl⟩
      · rw [h0, h1, h2]
        apply List.mem_append_right
        exact List.mem_singleton.mpr rfl

private theorem exactCount_zero_f1 (h10 : (1 : Fin q) ≠ 0) :
    ExactLineCount (InLineFiber1 (zeroMat3 (Fin q))) (qBinom q 3 1) := by
  rcases exactCount_allNormLines3 (q := q) h10 with ⟨L, hlen, hP, hmem⟩
  refine ⟨L, hlen, hP, fun v => ?_⟩
  rw [hmem v]
  constructor
  · rintro ⟨hn, _⟩
    refine ⟨hn, matVec_zeroMat3 v, fun w => ⟨0, fun i => ?_⟩⟩
    rw [matVec_zeroMat3, zero_mul]
  · rintro ⟨hn, _⟩; exact ⟨hn, trivial⟩

private theorem exactCount_zero_f2 (h10 : (1 : Fin q) ≠ 0) :
    ExactLineCount (InLineFiber2 (zeroMat3 (Fin q))) (qBinom q 3 1) := by
  rcases exactCount_allNormLines3 (q := q) h10 with ⟨L, hlen, hP, hmem⟩
  refine ⟨L, hlen, hP, fun v => ?_⟩
  rw [hmem v]
  constructor
  · rintro ⟨hn, _⟩
    refine ⟨hn, 0, fun i => ?_⟩
    rw [matVec_zeroMat3, zero_mul]
  · rintro ⟨hn, _⟩; exact ⟨hn, trivial⟩

private theorem exactCount_e01_f1 (hf : IsFieldRing (Fin q)) :
    ExactLineCount (InLineFiber1 (elemE01 (Fin q))) (qBinom q 1 0) := by
  have h10 := hf.1
  refine ⟨[mkVec3 1 0 0], rfl, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, fun v => ?_⟩
  constructor
  · intro hv
    have hveq : v = mkVec3 1 0 0 := List.mem_singleton.mp hv
    subst hveq
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · intro i
      rw [matVec_elemE01]
      split <;> rfl
    · intro w
      refine ⟨w ⟨1, by omega⟩, fun i => ?_⟩
      rw [matVec_elemE01]
      rcases i with ⟨val, hlt⟩
      match val, hlt with
      | 0, _ => rw [if_pos rfl]; exact (mul_one _).symm
      | 1, _ => rw [if_neg (by dsimp only; omega)]; exact (mul_zero _).symm
      | 2, _ => rw [if_neg (by dsimp only; omega)]; exact (mul_zero _).symm
  · rintro ⟨hnorm, hker, him⟩
    have hv1 : v ⟨1, by omega⟩ = 0 := by
      have h0 := hker ⟨0, by omega⟩
      rw [matVec_elemE01, if_pos rfl] at h0
      exact h0
    rcases him (mkVec3 0 1 0) with ⟨c, hc⟩
    have hc0 := hc ⟨0, by omega⟩
    rw [matVec_elemE01, if_pos rfl] at hc0
    have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero] at hc0
      exact h10 hc0
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      rcases hnorm with h0 | ⟨h0, _⟩ | ⟨h0, _, _⟩
      · exact h0
      · exact absurd h0 hv0_ne
      · exact absurd h0 hv0_ne
    have hc1 : c = 1 := by
      rw [hv0, mul_one] at hc0
      exact hc0.symm
    have hv2 : v ⟨2, by omega⟩ = 0 := by
      have h2 := hc ⟨2, by omega⟩
      rw [matVec_elemE01, if_neg (by dsimp only; omega), hc1, one_mul] at h2
      exact h2.symm
    have hveq : v = mkVec3 1 0 0 := by
      rw [mkVec3_eta v, hv0, hv1, hv2]
    exact List.mem_singleton.mpr hveq

private theorem exactCount_e01_f2 (hf : IsFieldRing (Fin q)) :
    ExactLineCount (InLineFiber2 (elemE01 (Fin q))) (qBinom q 2 1) := by
  have h10 := hf.1
  let L₁ : List (Fin 3 → Fin q) := (finRangeList q).map fun c => mkVec3 1 0 c
  let L₂ : List (Fin 3 → Fin q) := [mkVec3 0 0 1]
  refine ⟨L₁ ++ L₂, ?_, ?_, fun v => ?_⟩
  · rw [List.length_append, List.length_map, finRangeList_length, qBinom_2_1]; rfl
  · have hP₁ : L₁.Pairwise (· ≠ ·) :=
      pairwise_map_inj (fun c₁ c₂ heq => (mkVec3_inj heq).2.2) (finRangeList_pairwise q)
    have hP₂ : L₂.Pairwise (· ≠ ·) := List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
    refine pairwise_append hP₁ hP₂ ?_
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    have hy' : y = mkVec3 0 0 1 := List.mem_singleton.mp hy
    subst hy'
    exact h10 (mkVec3_inj heq).1
  · constructor
    · intro hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · rcases List.mem_map.mp hv1 with ⟨c, _, rfl⟩
        refine ⟨Or.inl rfl, 0, fun i => ?_⟩
        rw [matVec_elemE01, zero_mul]
        split <;> rfl
      · have hveq : v = mkVec3 0 0 1 := List.mem_singleton.mp hv2
        subst hveq
        refine ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), 0, fun i => ?_⟩
        rw [matVec_elemE01, zero_mul]
        split <;> rfl
    · rintro ⟨hnorm, c, hc⟩
      have hv1 : v ⟨1, by omega⟩ = 0 := by
        have h1 := hc ⟨1, by omega⟩
        rw [matVec_elemE01, if_neg (by dsimp only; omega)] at h1
        have h0 := hc ⟨0, by omega⟩
        rw [matVec_elemE01, if_pos rfl] at h0
        rcases hnorm with hv0 | ⟨hv0, hv1_1⟩ | ⟨_, hv1_0, _⟩
        · rw [hv0, mul_one] at h0
          rw [h0] at h1
          rcases field_mul_eq_zero_right hf h1.symm with hc0 | hc0
          · rw [h0, hc0]
          · rw [h0, hc0]
        · rw [hv0, mul_zero] at h0
          rw [hv1_1] at h0
          exact absurd h0 h10
        · exact hv1_0
      rw [mkVec3_eta v, hv1]
      rcases hnorm with h0 | ⟨_, h1⟩ | ⟨h0, _, h2⟩
      · rw [h0]
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨v ⟨2, by omega⟩, mem_finRangeList q _, rfl⟩
      · rw [hv1] at h1
        exact absurd h1.symm h10
      · rw [h0, h2]
        apply List.mem_append_right
        exact List.mem_singleton.mpr rfl

private theorem exactCount_j3_f1 (hf : IsFieldRing (Fin q)) :
    ExactLineCount (InLineFiber1 (jordanBlock (Fin q) 3)) 0 := by
  have h10 := hf.1
  refine ⟨[], rfl, List.Pairwise.nil, fun v => ?_⟩
  constructor
  · intro hv; cases hv
  · rintro ⟨_, hker, him⟩
    have hv1 : v ⟨1, by omega⟩ = 0 := by
      have h0 := hker ⟨0, by omega⟩
      rw [matVec_jordan3] at h0
      exact h0
    rcases him (mkVec3 0 0 1) with ⟨c, hc⟩
    have h1 := hc ⟨1, by omega⟩
    rw [matVec_jordan3] at h1
    dsimp only [mkVec3] at h1
    rw [hv1, mul_zero] at h1
    exact absurd h1 h10

private theorem exactCount_j3_f2 (hf : IsFieldRing (Fin q)) :
    ExactLineCount (InLineFiber2 (jordanBlock (Fin q) 3)) 1 := by
  have h10 := hf.1
  refine ⟨[mkVec3 1 0 0], rfl, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, fun v => ?_⟩
  constructor
  · intro hv
    have hveq : v = mkVec3 1 0 0 := List.mem_singleton.mp hv
    subst hveq
    refine ⟨Or.inl rfl, 0, fun i => ?_⟩
    rw [matVec_jordan3, zero_mul]
    rcases i with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · rintro ⟨hnorm, c, hc⟩
    have h2 := hc ⟨2, by omega⟩
    rw [matVec_jordanBlock, dif_neg (by dsimp only; omega)] at h2
    have h1 := hc ⟨1, by omega⟩
    rw [matVec_jordanBlock, dif_pos (by dsimp only; omega)] at h1
    have h0 := hc ⟨0, by omega⟩
    rw [matVec_jordanBlock, dif_pos (by dsimp only; omega)] at h0
    have hc0 : c = 0 := by
      rcases field_mul_eq_zero_right hf h2.symm with hc0 | hv2
      · exact hc0
      · rw [hv2] at h1
        rcases field_mul_eq_zero_right hf h1.symm with hc0 | hv1
        · exact hc0
        · rw [hv1] at h0
          rcases field_mul_eq_zero_right hf h0.symm with hc0 | hv0
          · exact hc0
          · rcases hnorm with h0' | ⟨_, h1'⟩ | ⟨_, _, h2'⟩
            · rw [hv0] at h0'; exact absurd h0'.symm h10
            · rw [hv1] at h1'; exact absurd h1'.symm h10
            · rw [hv2] at h2'; exact absurd h2'.symm h10
    have hv2 : v ⟨2, by omega⟩ = 0 := by rw [h1, hc0, zero_mul]
    have hv1 : v ⟨1, by omega⟩ = 0 := by rw [h0, hc0, zero_mul]
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      rcases hnorm with h0' | ⟨_, h1'⟩ | ⟨_, _, h2'⟩
      · exact h0'
      · rw [hv1] at h1'; exact absurd h1'.symm h10
      · rw [hv2] at h2'; exact absurd h2'.symm h10
    have hveq : v = mkVec3 1 0 0 := by
      rw [mkVec3_eta v, hv0, hv1, hv2]
    exact List.mem_singleton.mpr hveq

end GL3Section

-- ============================================================================
-- Section 4: Concrete Finite Field Witness F_2 (q = 2)
-- ============================================================================

private def f2Add (a b : Fin 2) : Fin 2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by omega)⟩
private def f2Mul (a b : Fin 2) : Fin 2 := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by omega)⟩
private def f2Zero : Fin 2 := ⟨0, by omega⟩
private def f2One : Fin 2 := ⟨1, by omega⟩
private def f2Neg (a : Fin 2) : Fin 2 := a
private def f2Nsmul (n : Nat) (a : Fin 2) : Fin 2 := if n % 2 = 0 then f2Zero else a
private def f2Zsmul (z : Int) (a : Fin 2) : Fin 2 := if z % 2 = 0 then f2Zero else a

private theorem part4_f2_witness :
    ∃ (_ : CommRing (Fin 2)),
      IsFieldRing (Fin 2) ∧
      qBinom 2 3 1 = 7 ∧ qBinom 2 2 1 = 3 ∧ qBinom 2 1 0 = 1 := by
  let f2CommRing : CommRing (Fin 2) := {

    add := f2Add
    add_assoc := by decide
    zero := f2Zero
    zero_add := by decide
    add_zero := by decide
    nsmul := f2Nsmul
    nsmul_zero := fun _ => rfl
    nsmul_succ := by
      intro n a
      change f2Nsmul (n + 1) a = f2Add (f2Nsmul n a) a
      rcases a with ⟨av, ha⟩
      unfold f2Nsmul f2Add f2Zero
      by_cases hn : n % 2 = 0
      · rw [if_pos hn, if_neg (by omega)]
        match av, ha with
        | 0, _ => rfl
        | 1, _ => rfl
      · rw [if_neg hn, if_pos (by omega)]
        match av, ha with
        | 0, _ => rfl
        | 1, _ => exact Fin.ext (by dsimp only)
    add_comm := by decide
    neg := f2Neg
    sub := f2Add
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := f2Zsmul
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := by
      intro n a
      change f2Zsmul ((n.succ : Nat) : Int) a = f2Add (f2Zsmul (n : Int) a) a
      rcases a with ⟨av, ha⟩
      unfold f2Zsmul f2Add f2Zero
      by_cases hn : (n : Int) % 2 = 0
      · rw [if_pos hn, if_neg (by omega)]
        match av, ha with
        | 0, _ => rfl
        | 1, _ => rfl
      · rw [if_neg hn, if_pos (by omega)]
        match av, ha with
        | 0, _ => rfl
        | 1, _ => exact Fin.ext (by dsimp only)
    zsmul_neg' := by
      intro n a
      change f2Zsmul (Int.negSucc n) a = f2Neg (f2Zsmul ((n.succ : Nat) : Int) a)
      rcases a with ⟨av, ha⟩
      unfold f2Zsmul f2Neg f2Zero
      by_cases hn : ((n.succ : Nat) : Int) % 2 = 0
      · rw [if_pos hn, if_pos (by omega)]
      · rw [if_neg hn, if_neg (by omega)]
    neg_add_cancel := by decide
    mul := f2Mul
    mul_assoc := by decide
    one := f2One
    one_mul := by decide
    mul_one := by decide
    left_distrib := by decide
    right_distrib := by decide
    zero_mul := by decide
    mul_zero := by decide
    mul_comm := by decide
  }
  refine ⟨f2CommRing, ⟨by decide, ?_⟩, rfl, rfl, rfl⟩
  intro x
  rcases x with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr ⟨⟨1, by omega⟩, rfl⟩

-- ============================================================================
-- Section 5: Final Assembly
-- ============================================================================

private theorem main_proof :
    (∀ (R : Type) [CommRing R],
      (1 : R) ≠ 0 → (∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) →
      (∀ (n s : Nat) (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop),
        IsPartialFlag V → InFlagFiber1 N V → InFlagFiber2 N V) ∧
      (∀ (n s : Nat) (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop),
        IsPartialFlag V → InFlagFiber1 N V → ∀ v i, matVec (matPow N s) v i = 0) ∧
      (∀ (n m : Nat) (N : Fin n → Fin n → R),
        IsUpperTri N → (∀ i j, matPow N m i j = 0) → IsStrictlyUpperTri N)) ∧
    (∀ (R : Type) [CommRing R],
      (1 : R) ≠ 0 →
      (∀ (n : Nat) (N : Fin n → Fin n → R) (W : (Fin n → R) → Prop),
        InFlagFiber1 N (maxParabolicFlag W) ↔
          ((∀ v, W v → ∀ i, matVec N v i = 0) ∧ (∀ w, W (matVec N w)))) ∧
      (∀ (n k : Nat), 3 ≤ n →
        (∀ W : (Fin n → R) → Prop, ¬ InFlagFiber1 (jordanBlock R n) (maxParabolicFlag W)) ∧
        InFlagFiber2 (jordanBlock R n) (maxParabolicFlag (stdSubspace n k)))) ∧
    (∀ (q : Nat) [CommRing (Fin q)],
      IsFieldRing (Fin q) →
      qBinom q 3 1 = q * q + q + 1 ∧
      qBinom q 2 1 = q + 1 ∧
      qBinom q 1 0 = 1 ∧
      ExactLineCount (InLineFiber1 (zeroMat3 (Fin q))) (qBinom q 3 1) ∧
      ExactLineCount (InLineFiber2 (zeroMat3 (Fin q))) (qBinom q 3 1) ∧
      ExactLineCount (InLineFiber1 (elemE01 (Fin q))) (qBinom q 1 0) ∧
      ExactLineCount (InLineFiber2 (elemE01 (Fin q))) (qBinom q 2 1) ∧
      ExactLineCount (InLineFiber1 (jordanBlock (Fin q) 3)) 0 ∧
      ExactLineCount (InLineFiber2 (jordanBlock (Fin q) 3)) 1) ∧
    (∃ (_ : CommRing (Fin 2)),
      IsFieldRing (Fin 2) ∧
      qBinom 2 3 1 = 7 ∧ qBinom 2 2 1 = 3 ∧ qBinom 2 1 0 = 1) := by
  refine ⟨?_, ?_, ?_, part4_f2_witness⟩
  · intro R _ h10 hdom
    exact ⟨fun _ _ => part1a_inclusion, fun _ _ => part1b_s_step_obstruction, part1c_borel_coincidence h10 hdom⟩
  · intro R _ h10
    exact ⟨fun _ => part2a_max_parabolic, part2b_jordan_separation h10⟩
  · intro q _ hf
    exact ⟨qBinom_3_1 q, qBinom_2_1 q, qBinom_1_0 q,
      exactCount_zero_f1 hf.1, exactCount_zero_f2 hf.1,
      exactCount_e01_f1 hf, exactCount_e01_f2 hf,
      exactCount_j3_f1 hf, exactCount_j3_f2 hf⟩

end OMA.P_mo_420541

theorem OMA.solution : type_of% @OMA.S_mo_420541.main :=
  OMA.P_mo_420541.main_proof
