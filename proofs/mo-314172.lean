import OMAStatements.S_mo_314172

namespace OMA.S_mo_314172

-- ============================================================================
-- Section 1: Finite Sums and Integer Matrix Algebra
-- ============================================================================

private lemma sumFinInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFinInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h ⟨k, Nat.lt_succ_self k⟩]

private lemma sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFinInt]
    rw [ih]
    rfl

private lemma sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFinInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => dsimp only [sumFinInt]; exact (Int.mul_zero c).symm
  | succ k ih =>
    dsimp only [sumFinInt]
    rw [ih (fun i => f i.castSucc), ← Int.mul_add]

private lemma sumFinInt_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  induction n with
  | zero => dsimp only [sumFinInt]; exact (Int.zero_mul c).symm
  | succ k ih =>
    dsimp only [sumFinInt]
    rw [ih (fun i => f i.castSucc), ← Int.add_mul]

private lemma sumFinInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
    sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [sumFinInt]
    exact (sumFinInt_zero n).symm
  | succ k ih =>
    dsimp only [sumFinInt]
    rw [ih (fun i j => f i.castSucc j)]
    exact (sumFinInt_add n (fun j => sumFinInt k (fun i => f i.castSucc j))
      (fun j => f ⟨k, Nat.lt_succ_self k⟩ j)).symm

private lemma sumFinInt_single (n : Nat) (t : Fin n) (c : Int) :
    sumFinInt n (fun l => if l = t then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    dsimp only [sumFinInt]
    if ht : t.val < k then
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ t := by
        intro heq
        have hval : k = t.val := congrArg Fin.val heq
        omega
      rw [if_neg hne, Int.add_zero]
      have hcongr : sumFinInt k (fun i => if i.castSucc = t then c else 0) =
          sumFinInt k (fun i => if i = ⟨t.val, ht⟩ then c else 0) := by
        apply sumFinInt_congr
        intro i
        if hi : i = ⟨t.val, ht⟩ then
          have hcs : i.castSucc = t := Fin.ext (by
            have h1 : i.val = t.val := congrArg Fin.val hi
            exact h1)
          rw [if_pos hi, if_pos hcs]
        else
          have hcs : i.castSucc ≠ t := by
            intro heq; apply hi
            have h1 : i.val = t.val := congrArg Fin.val heq
            exact Fin.ext h1
          rw [if_neg hi, if_neg hcs]
      rw [hcongr, ih ⟨t.val, ht⟩]
    else
      have hlt := t.isLt
      have heq : t = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
      subst heq
      rw [if_pos rfl]
      have hzero : sumFinInt k (fun i => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        refine (sumFinInt_congr k _ (fun _ => 0) ?_).trans (sumFinInt_zero k)
        intro i
        have hne : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := by
          intro h0
          have hval : i.val = k := congrArg Fin.val h0
          have hilt := i.isLt
          omega
        rw [if_neg hne]
      rw [hzero, Int.zero_add]

private lemma sumFinInt_single_symm (n : Nat) (t : Fin n) (c : Int) :
    sumFinInt n (fun l => if t = l then c else 0) = c := by
  have hcongr : sumFinInt n (fun l => if t = l then c else 0) =
      sumFinInt n (fun l => if l = t then c else 0) := by
    apply sumFinInt_congr
    intro l
    if h : t = l then
      rw [if_pos h, if_pos h.symm]
    else
      rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [hcongr, sumFinInt_single]

private lemma sumFinInt_split (n m : Nat) (f : Fin (n + m) → Int) :
    sumFinInt (n + m) f =
      sumFinInt n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) +
      sumFinInt m (fun j => f ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) := by
  induction m with
  | zero =>
    dsimp only [sumFinInt]
    rw [Int.add_zero]
    apply sumFinInt_congr
    intro i
    rfl
  | succ m' ih =>
    change sumFinInt (n + m') (fun i => f i.castSucc) + f ⟨n + m', Nat.lt_succ_self (n + m')⟩ = _
    rw [ih (fun i => f i.castSucc)]
    dsimp only [sumFinInt, Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega

private lemma matMul_id_right {m n : Nat} (A : Fin m → Fin n → Int) :
    matMul A (matId n) = A := by
  funext i j
  dsimp only [matMul, matId]
  have hcongr : sumFinInt n (fun l => A i l * if l = j then 1 else 0) =
      sumFinInt n (fun l => if l = j then A i j else 0) := by
    apply sumFinInt_congr
    intro l
    if h : l = j then
      subst h; rw [if_pos rfl, if_pos rfl, Int.mul_one]
    else
      rw [if_neg h, if_neg h, Int.mul_zero]
  rw [hcongr, sumFinInt_single]

private lemma matMul_id_left {m n : Nat} (A : Fin m → Fin n → Int) :
    matMul (matId m) A = A := by
  funext i j
  dsimp only [matMul, matId]
  have hcongr : sumFinInt m (fun l => (if i = l then 1 else 0) * A l j) =
      sumFinInt m (fun l => if i = l then A i j else 0) := by
    apply sumFinInt_congr
    intro l
    if h : i = l then
      subst h; rw [if_pos rfl, if_pos rfl, Int.one_mul]
    else
      rw [if_neg h, if_neg h, Int.zero_mul]
  rw [hcongr, sumFinInt_single_symm]

private lemma matMul_assoc {m n k r : Nat}
    (A : Fin m → Fin n → Int) (B : Fin n → Fin k → Int) (C : Fin k → Fin r → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  calc sumFinInt k (fun l => sumFinInt n (fun t => A i t * B t l) * C l j)
      = sumFinInt k (fun l => sumFinInt n (fun t => A i t * B t l * C l j)) := by
          apply sumFinInt_congr; intro l; exact (sumFinInt_mul_right n (C l j) _).symm
    _ = sumFinInt n (fun t => sumFinInt k (fun l => A i t * B t l * C l j)) :=
          sumFinInt_swap k n _
    _ = sumFinInt n (fun t => sumFinInt k (fun l => A i t * (B t l * C l j))) := by
          apply sumFinInt_congr; intro t; apply sumFinInt_congr; intro l; exact Int.mul_assoc _ _ _
    _ = sumFinInt n (fun t => A i t * sumFinInt k (fun l => B t l * C l j)) := by
          apply sumFinInt_congr; intro t; exact sumFinInt_mul_left k (A i t) _

private lemma matTrace_mul_comm {m n : Nat}
    (A : Fin m → Fin n → Int) (B : Fin n → Fin m → Int) :
    matTrace m (matMul A B) = matTrace n (matMul B A) := by
  dsimp only [matTrace, matMul]
  rw [sumFinInt_swap]
  apply sumFinInt_congr
  intro j
  apply sumFinInt_congr
  intro i
  exact Int.mul_comm (A i j) (B j i)

private lemma matTrace_blockTri {n m : Nat}
    (A : Fin n → Fin n → Int) (U : Fin n → Fin m → Int) (C : Fin m → Fin m → Int) :
    matTrace (n + m) (matBlockTri A U C) = matTrace n A + matTrace m C := by
  dsimp only [matTrace]
  rw [sumFinInt_split]
  congr 1
  · apply sumFinInt_congr
    intro i
    dsimp only [matBlockTri]
    rw [dif_pos i.isLt, dif_pos i.isLt]
  · apply sumFinInt_congr
    intro j
    dsimp only [matBlockTri]
    have hnot : ¬ (n + j.val < n) := by omega
    rw [dif_neg hnot, dif_neg hnot]
    have hsub : n + j.val - n = j.val := by omega
    have hfin : (⟨n + j.val - n, by omega⟩ : Fin m) = j := Fin.ext hsub
    rw [hfin]

private lemma finMatIso_rank (M N : FinMat) (h : FinMatIso M N) : M.rank = N.rank :=
  h.1

private lemma finMatIso_trace (M N : FinMat) (h : FinMatIso M N) :
    matTrace M.rank M.mat = matTrace N.rank N.mat := by
  rcases M with ⟨m, A⟩
  rcases N with ⟨n, B⟩
  rcases h with ⟨hr, P, Q, hPQ, hQP, hconj⟩
  dsimp only at hr hPQ hQP hconj
  subst hr
  dsimp only at hconj
  calc matTrace m A
      = matTrace m (matMul (matId m) A) := by rw [matMul_id_left]
    _ = matTrace m (matMul (matMul Q P) A) := by rw [hQP]
    _ = matTrace m (matMul Q (matMul P A)) := by rw [matMul_assoc]
    _ = matTrace m (matMul Q (matMul B P)) := by rw [hconj]
    _ = matTrace m (matMul (matMul B P) Q) := matTrace_mul_comm Q (matMul B P)
    _ = matTrace m (matMul B (matMul P Q)) := by rw [matMul_assoc]
    _ = matTrace m (matMul B (matId m)) := by rw [hPQ]
    _ = matTrace m B := by rw [matMul_id_right]

private lemma finMatCofiber_rank (M E N : FinMat) (h : FinMatCofiber M E N) :
    E.rank = M.rank + N.rank := by
  rcases h with ⟨U, hiso⟩
  exact finMatIso_rank E ⟨M.rank + N.rank, matBlockTri M.mat U N.mat⟩ hiso

private lemma finMatCofiber_trace (M E N : FinMat) (h : FinMatCofiber M E N) :
    matTrace E.rank E.mat = matTrace M.rank M.mat + matTrace N.rank N.mat := by
  rcases h with ⟨U, hiso⟩
  rw [finMatIso_trace E ⟨M.rank + N.rank, matBlockTri M.mat U N.mat⟩ hiso]
  exact matTrace_blockTri M.mat U N.mat

-- ============================================================================
-- Section 2: Euler Characteristic, Lefschetz Number, and K_0(AutoCW)
-- ============================================================================

private lemma eulerCharAux_iso : ∀ (k : Nat) (X Y : AutoCW), AutoCWIso X Y →
    eulerCharAux k X = eulerCharAux k Y
  | _, [], [], _ => rfl
  | k, M :: Xs, N :: Ys, ⟨hMN, hXY⟩ => by
    dsimp only [eulerCharAux]
    rw [finMatIso_rank M N hMN, eulerCharAux_iso (k + 1) Xs Ys hXY]
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h

private lemma eulerCharAux_add : ∀ (k : Nat) (X Y : AutoCW),
    eulerCharAux k (autoCWAdd X Y) = eulerCharAux k X + eulerCharAux k Y
  | _, [], Y => by dsimp only [autoCWAdd, eulerCharAux]; omega
  | _, M :: Xs, [] => by dsimp only [autoCWAdd, eulerCharAux]; omega
  | k, M :: Xs, N :: Ys => by
    dsimp only [autoCWAdd, eulerCharAux, finMatAdd]
    rw [eulerCharAux_add (k + 1) Xs Ys]
    have hnat : Int.ofNat (M.rank + N.rank) = Int.ofNat M.rank + Int.ofNat N.rank := rfl
    rw [hnat, Int.mul_add]
    omega

private lemma eulerCharAux_cofiber : ∀ (k : Nat) (A B C : AutoCW), AutoCWCofiber A B C →
    eulerCharAux k B = eulerCharAux k A + eulerCharAux k C
  | _, [], [], [], _ => rfl
  | k, M :: As, E :: Bs, N :: Cs, ⟨hMEN, hABC⟩ => by
    dsimp only [eulerCharAux]
    rw [finMatCofiber_rank M E N hMEN, eulerCharAux_cofiber (k + 1) As Bs Cs hABC]
    have hnat : Int.ofNat (M.rank + N.rank) = Int.ofNat M.rank + Int.ofNat N.rank := rfl
    rw [hnat, Int.mul_add]
    omega
  | _, [], [], _ :: _, h => False.elim h
  | _, [], _ :: _, [], h => False.elim h
  | _, [], _ :: _, _ :: _, h => False.elim h
  | _, _ :: _, [], [], h => False.elim h
  | _, _ :: _, [], _ :: _, h => False.elim h
  | _, _ :: _, _ :: _, [], h => False.elim h

private lemma lefschetzAux_iso : ∀ (k : Nat) (X Y : AutoCW), AutoCWIso X Y →
    lefschetzAux k X = lefschetzAux k Y
  | _, [], [], _ => rfl
  | k, M :: Xs, N :: Ys, ⟨hMN, hXY⟩ => by
    dsimp only [lefschetzAux]
    rw [finMatIso_trace M N hMN, lefschetzAux_iso (k + 1) Xs Ys hXY]
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h

private lemma lefschetzAux_add : ∀ (k : Nat) (X Y : AutoCW),
    lefschetzAux k (autoCWAdd X Y) = lefschetzAux k X + lefschetzAux k Y
  | _, [], Y => by dsimp only [autoCWAdd, lefschetzAux]; omega
  | _, M :: Xs, [] => by dsimp only [autoCWAdd, lefschetzAux]; omega
  | k, M :: Xs, N :: Ys => by
    dsimp only [autoCWAdd, lefschetzAux, finMatAdd, matBlockDiag]
    rw [matTrace_blockTri, lefschetzAux_add (k + 1) Xs Ys, Int.mul_add]
    omega

private lemma lefschetzAux_cofiber : ∀ (k : Nat) (A B C : AutoCW), AutoCWCofiber A B C →
    lefschetzAux k B = lefschetzAux k A + lefschetzAux k C
  | _, [], [], [], _ => rfl
  | k, M :: As, E :: Bs, N :: Cs, ⟨hMEN, hABC⟩ => by
    dsimp only [lefschetzAux]
    rw [finMatCofiber_trace M E N hMEN, lefschetzAux_cofiber (k + 1) As Bs Cs hABC, Int.mul_add]
    omega
  | _, [], [], _ :: _, h => False.elim h
  | _, [], _ :: _, [], h => False.elim h
  | _, [], _ :: _, _ :: _, h => False.elim h
  | _, _ :: _, [], [], h => False.elim h
  | _, _ :: _, [], _ :: _, h => False.elim h
  | _, _ :: _, _ :: _, [], h => False.elim h

private def evalSigned (F : AutoCW → Int) : List (Bool × AutoCW) → Int
  | [] => 0
  | (true, X) :: rest => F X + evalSigned F rest
  | (false, X) :: rest => -F X + evalSigned F rest

private lemma evalSigned_append (F : AutoCW → Int) (a b : List (Bool × AutoCW)) :
    evalSigned F (a ++ b) = evalSigned F a + evalSigned F b := by
  induction a with
  | nil => dsimp only [List.nil_append, evalSigned]; omega
  | cons p ps ih =>
    rcases p with ⟨s, X⟩
    cases s <;> (dsimp only [List.cons_append, evalSigned]; rw [ih]; omega)

private lemma evalSigned_respects (F : AutoCW → Int)
    (hiso : ∀ X Y, AutoCWIso X Y → F X = F Y)
    (hadd : ∀ X Y, F (autoCWAdd X Y) = F X + F Y)
    (hcof : ∀ A B C, AutoCWCofiber A B C → F B = F A + F C)
    {a b : List (Bool × AutoCW)} (hrel : K0Rel a b) :
    evalSigned F a = evalSigned F b := by
  induction hrel with
  | cancel_tf X => dsimp only [evalSigned]; omega
  | cancel_ft X => dsimp only [evalSigned]; omega
  | comm x y => rw [evalSigned_append, evalSigned_append]; omega
  | congr_left c _ _ _ ih => rw [evalSigned_append, evalSigned_append, ih]
  | congr_right _ _ c _ ih => rw [evalSigned_append, evalSigned_append, ih]
  | iso X Y h => dsimp only [evalSigned]; rw [hiso X Y h]
  | coprod X Y => dsimp only [evalSigned]; rw [hadd X Y]; omega
  | cofiber A B C h => dsimp only [evalSigned]; rw [hcof A B C h]; omega

private def evHom : K0AutoCW → Int :=
  Quot.lift (evalSigned eulerChar) (fun _ _ h =>
    evalSigned_respects eulerChar
      (fun X Y => eulerCharAux_iso 0 X Y)
      (fun X Y => eulerCharAux_add 0 X Y)
      (fun A B C => eulerCharAux_cofiber 0 A B C) h)

private def lefschetzHom : K0AutoCW → Int :=
  Quot.lift (evalSigned lefschetzNum) (fun _ _ h =>
    evalSigned_respects lefschetzNum
      (fun X Y => lefschetzAux_iso 0 X Y)
      (fun X Y => lefschetzAux_add 0 X Y)
      (fun A B C => lefschetzAux_cofiber 0 A B C) h)

private def addK0 (a b : K0AutoCW) : K0AutoCW :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk K0Rel (x ++ y))
      (fun b1 b2 h => Quot.sound (K0Rel.congr_left x b1 b2 h)) b)
    (fun a1 a2 h => by
      induction b using Quot.ind with
      | _ y => exact Quot.sound (K0Rel.congr_right a1 a2 y h)) a

private lemma evHom_add (a b : K0AutoCW) : evHom (addK0 a b) = evHom a + evHom b := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y => exact evalSigned_append eulerChar x y

private lemma lefschetzHom_add (a b : K0AutoCW) :
    lefschetzHom (addK0 a b) = lefschetzHom a + lefschetzHom b := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y => exact evalSigned_append lefschetzNum x y

private def k0Zero : K0AutoCW := Quot.mk K0Rel []

private def k0Scale : Nat → K0AutoCW → K0AutoCW
  | 0, _ => k0Zero
  | k + 1, x => addK0 x (k0Scale k x)

private lemma hom_zero (φ : K0AutoCW → Int) (hadd : ∀ a b, φ (addK0 a b) = φ a + φ b) :
    φ k0Zero = 0 := by
  have h0 : addK0 k0Zero k0Zero = k0Zero := rfl
  have h := hadd k0Zero k0Zero
  rw [h0] at h
  omega

private lemma hom_scale (φ : K0AutoCW → Int) (hadd : ∀ a b, φ (addK0 a b) = φ a + φ b)
    (k : Nat) (x : K0AutoCW) :
    φ (k0Scale k x) = Int.ofNat k * φ x := by
  induction k with
  | zero =>
    dsimp only [k0Scale]
    rw [hom_zero φ hadd]
    exact (Int.zero_mul (φ x)).symm
  | succ k' ih =>
    dsimp only [k0Scale]
    rw [hadd, ih]
    have hnat : Int.ofNat (k' + 1) = 1 + Int.ofNat k' := by
      change ((k' + 1 : Nat) : Int) = 1 + (k' : Int); omega
    rw [hnat, Int.add_mul, Int.one_mul]

private lemma swapMat2_sq : matMul swapMat2 swapMat2 = matId 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

private lemma part1_witnesses :
    IsAutoCW cwPt ∧ IsAutoCW cwTwoId ∧ IsAutoCW cwTwoSwap ∧
    matMul swapMat2 swapMat2 = matId 2 := by
  refine ⟨?_, ?_, ?_, swapMat2_sq⟩
  · intro M hM
    cases hM with
    | head => exact ⟨matId 1, matMul_id_left _, matMul_id_left _⟩
    | tail _ h => cases h
  · intro M hM
    cases hM with
    | head => exact ⟨matId 2, matMul_id_left _, matMul_id_left _⟩
    | tail _ h => cases h
  · intro M hM
    cases hM with
    | head => exact ⟨swapMat2, swapMat2_sq, swapMat2_sq⟩
    | tail _ h => cases h

private lemma part2_disproof :
    ∃ (ev L : K0AutoCW → Int) (add : K0AutoCW → K0AutoCW → K0AutoCW),
      (∀ x y, add (Quot.mk K0Rel x) (Quot.mk K0Rel y) = Quot.mk K0Rel (x ++ y)) ∧
      (∀ X, ev (k0Class X) = eulerChar X) ∧
      (∀ X, L (k0Class X) = lefschetzNum X) ∧
      (∀ a b, ev (add a b) = ev a + ev b) ∧
      (∀ a b, L (add a b) = L a + L b) ∧
      ev (k0Class cwTwoId) = ev (k0Class cwTwoSwap) ∧
      k0Class cwTwoId ≠ k0Class cwTwoSwap ∧
      ¬ (∀ a b : K0AutoCW, ev a = ev b → a = b) ∧
      ¬ ∃ φ : K0AutoCW → Int,
          (∀ a b, φ (add a b) = φ a + φ b) ∧
          (∀ a b, φ a = φ b → a = b) := by
  refine ⟨evHom, lefschetzHom, addK0, ?_, ?_, ?_, evHom_add, lefschetzHom_add, ?_, ?_, ?_, ?_⟩
  · intro x y; rfl
  · intro X; change eulerChar X + 0 = eulerChar X; omega
  · intro X; change lefschetzNum X + 0 = lefschetzNum X; omega
  · rfl
  · intro hEq
    have hL := congrArg lefschetzHom hEq
    have h1 : lefschetzHom (k0Class cwTwoId) = 2 := rfl
    have h2 : lefschetzHom (k0Class cwTwoSwap) = 0 := rfl
    rw [h1, h2] at hL
    omega
  · intro hinj
    have hEq := hinj (k0Class cwTwoId) (k0Class cwTwoSwap) rfl
    have hL := congrArg lefschetzHom hEq
    have h1 : lefschetzHom (k0Class cwTwoId) = 2 := rfl
    have h2 : lefschetzHom (k0Class cwTwoSwap) = 0 := rfl
    rw [h1, h2] at hL
    omega
  · rintro ⟨φ, hadd, hinj⟩
    have hφ0 := hom_zero φ hadd
    have hLp : lefschetzHom (k0Class cwPt) = 1 := rfl
    have hLs : lefschetzHom (k0Class cwTwoSwap) = 0 := rfl
    have hEp : evHom (k0Class cwPt) = 1 := rfl
    have hEs : evHom (k0Class cwTwoSwap) = 2 := rfl
    have hE0 : evHom k0Zero = 0 := rfl
    have hL0 : lefschetzHom k0Zero = 0 := rfl
    have ha_ne : φ (k0Class cwPt) ≠ 0 := by
      intro hz
      have hEq := hinj (k0Class cwPt) k0Zero (hz.trans hφ0.symm)
      have := congrArg evHom hEq
      rw [hEp, hE0] at this; omega
    have hb_ne : φ (k0Class cwTwoSwap) ≠ 0 := by
      intro hz
      have hEq := hinj (k0Class cwTwoSwap) k0Zero (hz.trans hφ0.symm)
      have := congrArg evHom hEq
      rw [hEs, hE0] at this; omega
    let a := φ (k0Class cwPt)
    let b := φ (k0Class cwTwoSwap)
    if ha : a > 0 then
      if hb : b > 0 then
        have hna : Int.ofNat a.toNat = a := Int.toNat_of_nonneg (by omega)
        have hnb : Int.ofNat b.toNat = b := Int.toNat_of_nonneg (by omega)
        have hφeq : φ (k0Scale b.toNat (k0Class cwPt)) = φ (k0Scale a.toNat (k0Class cwTwoSwap)) := by
          rw [hom_scale φ hadd, hom_scale φ hadd, hnb, hna]
          exact Int.mul_comm b a
        have hEq := hinj _ _ hφeq
        have hL := congrArg lefschetzHom hEq
        rw [hom_scale lefschetzHom lefschetzHom_add, hom_scale lefschetzHom lefschetzHom_add,
            hnb, hna, hLp, hLs, Int.mul_one, Int.mul_zero] at hL
        omega
      else
        have hna : Int.ofNat a.toNat = a := Int.toNat_of_nonneg (by omega)
        have hnb : Int.ofNat (-b).toNat = -b := Int.toNat_of_nonneg (by omega)
        have hφeq : φ (addK0 (k0Scale (-b).toNat (k0Class cwPt))
                             (k0Scale a.toNat (k0Class cwTwoSwap))) = φ k0Zero := by
          rw [hadd, hom_scale φ hadd, hom_scale φ hadd, hnb, hna, hφ0]
          change -b * a + a * b = 0
          rw [Int.neg_mul, Int.mul_comm b a]
          omega
        have hEq := hinj _ _ hφeq
        have hL := congrArg lefschetzHom hEq
        rw [lefschetzHom_add, hom_scale lefschetzHom lefschetzHom_add,
            hom_scale lefschetzHom lefschetzHom_add, hnb, hna, hLp, hLs, hL0,
            Int.mul_one, Int.mul_zero] at hL
        omega
    else
      if hb : b > 0 then
        have hna : Int.ofNat (-a).toNat = -a := Int.toNat_of_nonneg (by omega)
        have hnb : Int.ofNat b.toNat = b := Int.toNat_of_nonneg (by omega)
        have hφeq : φ (addK0 (k0Scale b.toNat (k0Class cwPt))
                             (k0Scale (-a).toNat (k0Class cwTwoSwap))) = φ k0Zero := by
          rw [hadd, hom_scale φ hadd, hom_scale φ hadd, hnb, hna, hφ0]
          change b * a + -a * b = 0
          rw [Int.neg_mul, Int.mul_comm b a]
          omega
        have hEq := hinj _ _ hφeq
        have hL := congrArg lefschetzHom hEq
        rw [lefschetzHom_add, hom_scale lefschetzHom lefschetzHom_add,
            hom_scale lefschetzHom lefschetzHom_add, hnb, hna, hLp, hLs, hL0,
            Int.mul_one, Int.mul_zero] at hL
        omega
      else
        have hna : Int.ofNat (-a).toNat = -a := Int.toNat_of_nonneg (by omega)
        have hnb : Int.ofNat (-b).toNat = -b := Int.toNat_of_nonneg (by omega)
        have hφeq : φ (k0Scale (-b).toNat (k0Class cwPt)) =
            φ (k0Scale (-a).toNat (k0Class cwTwoSwap)) := by
          rw [hom_scale φ hadd, hom_scale φ hadd, hnb, hna,
              Int.neg_mul, Int.neg_mul, Int.mul_comm b a]
        have hEq := hinj _ _ hφeq
        have hL := congrArg lefschetzHom hEq
        rw [hom_scale lefschetzHom lefschetzHom_add, hom_scale lefschetzHom lefschetzHom_add,
            hnb, hna, hLp, hLs, Int.mul_one, Int.mul_zero] at hL
        omega

-- ============================================================================
-- Section 3: Positive Case — Finite Poset Incidence Bijection (Mobius Inversion)
-- ============================================================================

/-- Truncated sum sum_{i < m} f ⟨i, _⟩ for m <= n. -/
private def sumPrefix {n : Nat} (f : Fin n → Int) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m + 1, hm => sumPrefix f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩

private lemma sumPrefix_congr {n : Nat} (f g : Fin n → Int) (m : Nat) (hm : m ≤ n)
    (h : ∀ (k : Nat) (hk : k < m), f ⟨k, Nat.lt_of_lt_of_le hk hm⟩ = g ⟨k, Nat.lt_of_lt_of_le hk hm⟩) :
    sumPrefix f m hm = sumPrefix g m hm := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    dsimp only [sumPrefix]
    rw [ih (Nat.le_of_succ_le hm) (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h m' (Nat.lt_succ_self m')]

private lemma sumPrefix_eq_sumFinInt {n : Nat} (f : Fin n → Int) :
    sumPrefix f n (Nat.le_refl n) = sumFinInt n f := by
  have hgen : ∀ (m : Nat) (hm : m ≤ n),
      sumPrefix f m hm = sumFinInt m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m' ih =>
      intro hm
      dsimp only [sumPrefix, sumFinInt, Fin.castSucc, Fin.castAdd, Fin.castLE]
      rw [ih (Nat.le_of_succ_le hm)]
  rw [hgen n (Nat.le_refl n)]

private lemma sumPrefix_tail_zero {n : Nat} (f : Fin n → Int) (m k : Nat)
    (hmk : m ≤ k) (hk : k ≤ n)
    (hz : ∀ (t : Nat) (ht : t < k), m ≤ t → f ⟨t, Nat.lt_of_lt_of_le ht hk⟩ = 0) :
    sumPrefix f k hk = sumPrefix f m (Nat.le_trans hmk hk) := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k' ih =>
    if hlt : m ≤ k' then
      dsimp only [sumPrefix]
      rw [hz k' (Nat.lt_succ_self k') hlt, Int.add_zero]
      exact ih hlt (Nat.le_of_succ_le hk) (fun t ht hmt => hz t (Nat.lt_succ_of_lt ht) hmt)
    else
      have hmeq : m = k' + 1 := by omega
      subst hmeq; rfl

private lemma posetIncidenceEval_eq_prefix (n : Nat) (le : Fin n → Fin n → Bool)
    (hrefl : ∀ i : Fin n, le i i = true)
    (htopo : ∀ i j : Fin n, le i j = true → i.val ≤ j.val)
    (c : Fin n → Int) (j : Fin n) :
    posetIncidenceEval n le c j =
      sumPrefix (fun i => if le i j then c i else 0) j.val (Nat.le_of_lt j.isLt) + c j := by
  dsimp only [posetIncidenceEval]
  rw [← sumPrefix_eq_sumFinInt]
  have hstep := sumPrefix_tail_zero (fun i => if le i j then c i else 0)
    (j.val + 1) n j.isLt (Nat.le_refl n) (by
      intro t ht hmt
      cases hle : le ⟨t, ht⟩ j
      · rfl
      · exfalso
        have := htopo ⟨t, ht⟩ j hle
        dsimp only at this
        omega)
  rw [hstep]
  dsimp only [sumPrefix]
  have hjj : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.eta j j.isLt
  rw [hjj, hrefl j, if_pos rfl]

/-- Explicit recursive Mobius inversion for a topologically ordered finite poset. -/
private def mobiusInvAux (n : Nat) (le : Fin n → Fin n → Bool) (v : Fin n → Int) :
    (k : Nat) → k < n → Int
  | k, hk =>
    v ⟨k, hk⟩ - sumPrefix (fun i =>
      if hi : i.val < k then
        if le i ⟨k, hk⟩ then mobiusInvAux n le v i.val (Nat.lt_trans hi hk) else 0
      else 0) k (Nat.le_of_lt hk)

private lemma part3_poset_bijection (n : Nat) (le : Fin n → Fin n → Bool)
    (hrefl : ∀ i : Fin n, le i i = true)
    (htopo : ∀ i j : Fin n, le i j = true → i.val ≤ j.val) :
    (∀ c1 c2 : Fin n → Int,
      posetIncidenceEval n le c1 = posetIncidenceEval n le c2 → c1 = c2) ∧
    (∀ v : Fin n → Int, ∃ c : Fin n → Int, posetIncidenceEval n le c = v) := by
  constructor
  · intro c1 c2 hEq
    have hpt : ∀ (k : Nat) (hk : k < n), c1 ⟨k, hk⟩ = c2 ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        have hj := congrFun hEq ⟨k, hk⟩
        rw [posetIncidenceEval_eq_prefix n le hrefl htopo c1 ⟨k, hk⟩,
            posetIncidenceEval_eq_prefix n le hrefl htopo c2 ⟨k, hk⟩] at hj
        dsimp only at hj
        have hpref : sumPrefix (fun i => if le i ⟨k, hk⟩ then c1 i else 0) k (Nat.le_of_lt hk) =
            sumPrefix (fun i => if le i ⟨k, hk⟩ then c2 i else 0) k (Nat.le_of_lt hk) := by
          apply sumPrefix_congr
          intro t ht
          rw [ih t ht (Nat.lt_trans ht hk)]
        rw [hpref] at hj
        omega
    funext j
    exact hpt j.val j.isLt
  · intro v
    refine ⟨fun j => mobiusInvAux n le v j.val j.isLt, ?_⟩
    funext j
    rw [posetIncidenceEval_eq_prefix n le hrefl htopo _ j]
    have hdef : mobiusInvAux n le v j.val j.isLt =
        v ⟨j.val, j.isLt⟩ - sumPrefix (fun i =>
          if hi : i.val < j.val then
            if le i ⟨j.val, j.isLt⟩ then mobiusInvAux n le v i.val (Nat.lt_trans hi j.isLt) else 0
          else 0) j.val (Nat.le_of_lt j.isLt) := by
      rw [mobiusInvAux]
    have hpref : sumPrefix (fun i => if le i j then mobiusInvAux n le v i.val i.isLt else 0)
          j.val (Nat.le_of_lt j.isLt) =
        sumPrefix (fun i =>
          if hi : i.val < j.val then
            if le i ⟨j.val, j.isLt⟩ then mobiusInvAux n le v i.val (Nat.lt_trans hi j.isLt) else 0
          else 0) j.val (Nat.le_of_lt j.isLt) := by
      apply sumPrefix_congr
      intro t ht
      rw [dif_pos ht]
    rw [hpref, hdef]
    have hjj : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.eta j j.isLt
    rw [hjj]
    omega

end OMA.S_mo_314172

-- ============================================================================
-- Final Exported Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_314172.main :=
  ⟨OMA.S_mo_314172.part1_witnesses,
   OMA.S_mo_314172.part2_disproof,
   OMA.S_mo_314172.part3_poset_bijection⟩
