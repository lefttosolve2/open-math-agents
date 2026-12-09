import OMAStatements.S_mo_71386

/-!
# Proof of `mo-71386`: Nelson Natural Number Objects in Categories

Constructive proof (zero `Classical.choice`, depending only on `[propext, Quot.sound]`)
of the Nelson NNO theorem.
-/

namespace OMA.P_mo_71386

open OMA.S_mo_71386

/-! ## Part 1: Universal Property Rigidity of Lawvere NNOs -/

theorem lawvereNNO_unique (C : SmallCat) (T : TerminalObj C)
    (N1 N2 : LawvereNNO C T) :
    Nonempty (NNOIso C T N1 N2) ∧
      ∀ (f g : NNOMor C T N1 N2), f.hom = g.hom := by
  let toM : NNOMor C T N1 N2 :=
    { hom := N1.iter N2.zero N2.succ
      map_zero := N1.iter_zero N2.zero N2.succ
      map_succ := N1.iter_succ N2.zero N2.succ }
  let invM : NNOMor C T N2 N1 :=
    { hom := N2.iter N1.zero N1.succ
      map_zero := N2.iter_zero N1.zero N1.succ
      map_succ := N2.iter_succ N1.zero N1.succ }
  have h_id1 : C.id N1.obj = N1.iter N1.zero N1.succ :=
    N1.iter_uniq N1.zero N1.succ (C.id N1.obj) (C.id_comp N1.zero)
      ((C.id_comp N1.succ).trans (C.comp_id N1.succ).symm)
  have h_inv_to : C.comp invM.hom toM.hom = C.id N1.obj := by
    have h1 : C.comp (C.comp invM.hom toM.hom) N1.zero = N1.zero := by
      rw [C.comp_assoc, toM.map_zero, invM.map_zero]
    have h2 : C.comp (C.comp invM.hom toM.hom) N1.succ =
        C.comp N1.succ (C.comp invM.hom toM.hom) := by
      rw [C.comp_assoc, toM.map_succ, ← C.comp_assoc, invM.map_succ, C.comp_assoc]
    exact (N1.iter_uniq N1.zero N1.succ _ h1 h2).trans h_id1.symm
  have h_id2 : C.id N2.obj = N2.iter N2.zero N2.succ :=
    N2.iter_uniq N2.zero N2.succ (C.id N2.obj) (C.id_comp N2.zero)
      ((C.id_comp N2.succ).trans (C.comp_id N2.succ).symm)
  have h_to_inv : C.comp toM.hom invM.hom = C.id N2.obj := by
    have h1 : C.comp (C.comp toM.hom invM.hom) N2.zero = N2.zero := by
      rw [C.comp_assoc, invM.map_zero, toM.map_zero]
    have h2 : C.comp (C.comp toM.hom invM.hom) N2.succ =
        C.comp N2.succ (C.comp toM.hom invM.hom) := by
      rw [C.comp_assoc, invM.map_succ, ← C.comp_assoc, toM.map_succ, C.comp_assoc]
    exact (N2.iter_uniq N2.zero N2.succ _ h1 h2).trans h_id2.symm
  refine ⟨⟨⟨toM, invM, h_inv_to, h_to_inv⟩⟩, ?_⟩
  intro f g
  have hf := N1.iter_uniq N2.zero N2.succ f.hom f.map_zero f.map_succ
  have hg := N1.iter_uniq N2.zero N2.succ g.hom g.map_zero g.map_succ
  exact hf.trans hg.symm

/-! ## Part 2: Parameterized NNOs Force Total Addition, Multiplication, Exponentiation -/

private theorem pair_comp (F : FinProdCat) {X Y A B : F.C.Obj}
    (f : F.C.Hom Y A) (g : F.C.Hom Y B) (k : F.C.Hom X Y) :
    F.C.comp ((F.prod A B).pair f g) k =
      (F.prod A B).pair (F.C.comp f k) (F.C.comp g k) := by
  apply (F.prod A B).pair_uniq
  · rw [← F.C.comp_assoc, (F.prod A B).fst_pair]
  · rw [← F.C.comp_assoc, (F.prod A B).snd_pair]

theorem paramNNO_arith_and_exp (F : FinProdCat) (N : ParamNNO F) :
    ∃ (A : InternalArith F N.obj N.zero N.succ),
      Nonempty (InternalExp F N.obj N.zero N.succ A) := by
  let P := F.prod N.obj N.obj
  let zeroPair : F.C.Hom N.obj P.obj :=
    P.pair (F.C.id N.obj) (F.C.comp N.zero (F.term.bang N.obj))
  let idSucc : F.C.Hom P.obj P.obj := prodMap F (F.C.id N.obj) N.succ
  -- First projection satisfies parameterized recursion with g = id, f = id
  have h_fst_zero : F.C.comp P.fst zeroPair = F.C.id N.obj := P.fst_pair _ _
  have h_fst_succ : F.C.comp P.fst idSucc = F.C.comp (F.C.id N.obj) P.fst := by
    dsimp only [idSucc, prodMap]
    rw [P.fst_pair]
  have h_fst_eq : P.fst = N.prec (F.C.id N.obj) (F.C.id N.obj) :=
    N.prec_uniq (F.C.id N.obj) (F.C.id N.obj) P.fst h_fst_zero h_fst_succ
  -- Addition: x + 0 = x, x + s(y) = s(x + y)
  let addHom : F.C.Hom P.obj N.obj := N.prec (F.C.id N.obj) N.succ
  have h_add_zero : F.C.comp addHom zeroPair = F.C.id N.obj :=
    N.prec_zero (F.C.id N.obj) N.succ
  have h_add_succ : F.C.comp addHom idSucc = F.C.comp N.succ addHom :=
    N.prec_succ (F.C.id N.obj) N.succ
  -- Multiplication via accumulator on N × N: (x, acc) ↦ (x, acc + x)
  let mulStep : F.C.Hom P.obj P.obj :=
    P.pair P.fst (F.C.comp addHom (P.pair P.snd P.fst))
  let mulPair : F.C.Hom P.obj P.obj := N.prec zeroPair mulStep
  have h_mulPair_fst : F.C.comp P.fst mulPair = P.fst := by
    have hz : F.C.comp (F.C.comp P.fst mulPair) zeroPair = F.C.id N.obj := by
      rw [F.C.comp_assoc, N.prec_zero, P.fst_pair]
    have hs : F.C.comp (F.C.comp P.fst mulPair) idSucc =
        F.C.comp (F.C.id N.obj) (F.C.comp P.fst mulPair) := by
      rw [F.C.comp_assoc, N.prec_succ, ← F.C.comp_assoc]
      dsimp only [mulStep]
      rw [P.fst_pair, F.C.id_comp]
    exact (N.prec_uniq (F.C.id N.obj) (F.C.id N.obj) _ hz hs).trans h_fst_eq.symm
  let mulHom : F.C.Hom P.obj N.obj := F.C.comp P.snd mulPair
  have h_mul_zero : F.C.comp mulHom zeroPair = F.C.comp N.zero (F.term.bang N.obj) := by
    dsimp only [mulHom]
    rw [F.C.comp_assoc, N.prec_zero]
    exact P.snd_pair _ _
  have h_mul_succ : F.C.comp mulHom idSucc =
      F.C.comp addHom (P.pair mulHom P.fst) := by
    dsimp only [mulHom]
    rw [F.C.comp_assoc, N.prec_succ, ← F.C.comp_assoc]
    dsimp only [mulStep]
    rw [P.snd_pair, F.C.comp_assoc, pair_comp, h_mulPair_fst]
  let arith : InternalArith F N.obj N.zero N.succ :=
    { add := addHom
      mul := mulHom
      add_zero := h_add_zero
      add_succ := h_add_succ
      mul_zero := h_mul_zero
      mul_succ := h_mul_succ }
  -- Exponentiation via accumulator on N × N: (x, acc) ↦ (x, acc * x)
  let onePair : F.C.Hom N.obj P.obj :=
    P.pair (F.C.id N.obj) (F.C.comp (F.C.comp N.succ N.zero) (F.term.bang N.obj))
  let expStep : F.C.Hom P.obj P.obj :=
    P.pair P.fst (F.C.comp mulHom (P.pair P.snd P.fst))
  let expPair : F.C.Hom P.obj P.obj := N.prec onePair expStep
  have h_expPair_fst : F.C.comp P.fst expPair = P.fst := by
    have hz : F.C.comp (F.C.comp P.fst expPair) zeroPair = F.C.id N.obj := by
      rw [F.C.comp_assoc, N.prec_zero]
      exact P.fst_pair _ _
    have hs : F.C.comp (F.C.comp P.fst expPair) idSucc =
        F.C.comp (F.C.id N.obj) (F.C.comp P.fst expPair) := by
      rw [F.C.comp_assoc, N.prec_succ, ← F.C.comp_assoc]
      dsimp only [expStep]
      rw [P.fst_pair, F.C.id_comp]
    exact (N.prec_uniq (F.C.id N.obj) (F.C.id N.obj) _ hz hs).trans h_fst_eq.symm
  let expHom : F.C.Hom P.obj N.obj := F.C.comp P.snd expPair
  have h_exp_zero : F.C.comp expHom zeroPair =
      F.C.comp (F.C.comp N.succ N.zero) (F.term.bang N.obj) := by
    dsimp only [expHom]
    rw [F.C.comp_assoc, N.prec_zero]
    exact P.snd_pair _ _
  have h_exp_succ : F.C.comp expHom idSucc =
      F.C.comp mulHom (P.pair expHom P.fst) := by
    dsimp only [expHom]
    rw [F.C.comp_assoc, N.prec_succ, ← F.C.comp_assoc]
    dsimp only [expStep]
    rw [P.snd_pair, F.C.comp_assoc, pair_comp, h_expPair_fst]
  exact ⟨arith, ⟨{ exp := expHom, exp_zero := h_exp_zero, exp_succ := h_exp_succ }⟩⟩

/-! ## Part 3: Constructive Non-Standard Model of Robinson's `Q` (`Option Nat`) -/

private def optSucc : Option Nat → Option Nat
  | some n => some (n + 1)
  | none => none

private def optAdd : Option Nat → Option Nat → Option Nat
  | some m, some n => some (m + n)
  | _, _ => none

private def optMul : Option Nat → Option Nat → Option Nat
  | some m, some n => some (m * n)
  | none, some 0 => some 0
  | none, some (_ + 1) => none
  | _, none => none

private def nonstandardQModel : RobinsonQModel where
  Carrier := Option Nat
  zero := some 0
  succ := optSucc
  add := optAdd
  mul := optMul
  q1 x h := by
    cases x with
    | none => cases h
    | some n => cases h
  q2 x y h := by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some _ => cases h
    | some a =>
      cases y with
      | none => cases h
      | some b =>
        simp [optSucc] at h
        exact congrArg some h
  q3 x hx := by
    cases x with
    | none => exact ⟨none, rfl⟩
    | some n =>
      cases n with
      | zero => exact False.elim (hx rfl)
      | succ k => exact ⟨some k, rfl⟩
  q4 x := by
    cases x <;> rfl
  q5 x y := by
    cases x <;> cases y <;> rfl
  q6 x := by
    cases x <;> simp [optMul]
  q7 x y := by
    cases x with
    | some m =>
      cases y with
      | some n => simp [optSucc, optAdd, optMul, Nat.mul_succ]
      | none => rfl
    | none =>
      cases y with
      | some n =>
        cases n <;> rfl
      | none => rfl

private def standardCut : CommSemiringCut nonstandardQModel where
  mem x := ∃ n : Nat, x = some n
  mem_zero := ⟨0, rfl⟩
  mem_succ x hx := by
    rcases hx with ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  mem_add x y hx hy := by
    rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    exact ⟨m + n, rfl⟩
  mem_mul x y hx hy := by
    rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    exact ⟨m * n, rfl⟩
  add_comm x y hx hy := by
    rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    exact congrArg some (Nat.add_comm m n)
  add_assoc x y z hx hy hz := by
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    rcases hz with ⟨c, rfl⟩
    exact congrArg some (Nat.add_assoc a b c)
  zero_add x hx := by
    rcases hx with ⟨n, rfl⟩
    exact congrArg some (Nat.zero_add n)
  mul_comm x y hx hy := by
    rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    exact congrArg some (Nat.mul_comm m n)
  mul_assoc x y z hx hy hz := by
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    rcases hz with ⟨c, rfl⟩
    exact congrArg some (Nat.mul_assoc a b c)
  zero_mul x hx := by
    rcases hx with ⟨n, rfl⟩
    exact congrArg some (Nat.zero_mul n)
  left_distrib x y z hx hy hz := by
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    rcases hz with ⟨c, rfl⟩
    exact congrArg some (Nat.mul_add a b c)

theorem nonstandardQ_witness :
    ∃ (M : RobinsonQModel),
      (¬ ∃ f : M.Carrier → Nat, ∀ x, f (M.succ x) = f x + 1) ∧
      (∃ x : M.Carrier, M.mul M.zero x ≠ M.zero) ∧
      Nonempty (CommSemiringCut M) := by
  refine ⟨nonstandardQModel, ?_, ?_, ⟨standardCut⟩⟩
  · rintro ⟨f, hf⟩
    have h := hf none
    change f none = f none + 1 at h
    omega
  · refine ⟨none, ?_⟩
    intro h
    cases h

/-! ## Part 4 & 5: Vector Sums, `PolyCat`, Non-Existence of Exponential, Bounded Recursion -/

private theorem vecSum_zero (v : Fin 0 → Nat) : vecSum v = 0 := rfl

private theorem vecSum_one (v : Fin 1 → Nat) : vecSum v = v ⟨0, Nat.zero_lt_one⟩ := by
  simp [vecSum, Fin.foldl_succ_last, Fin.foldl_zero]

private theorem vecSum_two (v : Fin 2 → Nat) :
    vecSum v = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
  simp [vecSum, Fin.foldl_succ_last, Fin.foldl_zero]

private theorem vecSum_addCases {m n : Nat} (u : Fin m → Nat) (v : Fin n → Nat) :
    vecSum (fun i => Fin.addCases (m := m) (n := n) (motive := fun _ => Nat) u v i) =
      vecSum u + vecSum v := by
  induction n with
  | zero =>
    have hfn : (fun i => Fin.addCases (m := m) (n := 0) (motive := fun _ => Nat) u v i) = u := by
      funext i
      exact Fin.addCases_left (m := m) (n := 0) (motive := fun _ => Nat) i
    rw [hfn, vecSum_zero]
    exact (Nat.add_zero _).symm
  | succ k ih =>
    have h_last : Fin.addCases (m := m) (n := k + 1) (motive := fun _ => Nat) u v
        (Fin.last (m + k)) = v (Fin.last k) := by
      have hcast : Fin.last (m + k) = Fin.natAdd m (Fin.last k) := by
        ext; simp [Fin.last, Fin.natAdd]
      rw [hcast]
      exact Fin.addCases_right (m := m) (n := k + 1) (motive := fun _ => Nat) (Fin.last k)
    have h_init : (fun i : Fin (m + k) =>
        Fin.addCases (m := m) (n := k + 1) (motive := fun _ => Nat) u v i.castSucc) =
        (fun i => Fin.addCases (m := m) (n := k) (motive := fun _ => Nat) u
          (fun j : Fin k => v j.castSucc) i) := by
      funext i
      by_cases hi : i.val < m
      · let i' : Fin m := ⟨i.val, hi⟩
        have h1 : i = Fin.castAdd k i' := by ext; rfl
        have h2 : i.castSucc = Fin.castAdd (k + 1) i' := by ext; rfl
        rw [h2, h1, Fin.addCases_left, Fin.addCases_left]
      · let j' : Fin k := ⟨i.val - m, by omega⟩
        have h1 : i = Fin.natAdd m j' := by ext; simp [j', Fin.natAdd]; omega
        have h2 : i.castSucc = Fin.natAdd m j'.castSucc := by
          ext; simp [j', Fin.natAdd]; omega
        rw [h2, h1, Fin.addCases_right, Fin.addCases_right]
    change Fin.foldl (m + k + 1)
      (fun acc i => acc + Fin.addCases (m := m) (n := k + 1) (motive := fun _ => Nat) u v i) 0 =
      vecSum u + vecSum v
    rw [Fin.foldl_succ_last, h_last]
    have h_fold : Fin.foldl (m + k)
        (fun acc i => acc + Fin.addCases (m := m) (n := k + 1) (motive := fun _ => Nat) u v i.castSucc) 0 =
        vecSum (fun i => Fin.addCases (m := m) (n := k) (motive := fun _ => Nat) u
          (fun j : Fin k => v j.castSucc) i) := by
      rw [← h_init]; rfl
    rw [h_fold, ih (fun j : Fin k => v j.castSucc)]
    unfold vecSum
    rw [Fin.foldl_succ_last (n := k) (f := fun acc i => acc + v i)]
    dsimp only
    omega

private theorem addCases_eta {m n : Nat} (w : Fin (m + n) → Nat) :
    (fun i => Fin.addCases (m := m) (n := n) (motive := fun _ => Nat)
      (fun j => w (Fin.castAdd n j)) (fun j => w (Fin.natAdd m j)) i) = w := by
  funext i
  by_cases hi : i.val < m
  · let i' : Fin m := ⟨i.val, hi⟩
    have h1 : i = Fin.castAdd n i' := by ext; rfl
    rw [h1, Fin.addCases_left]
  · let j' : Fin n := ⟨i.val - m, by omega⟩
    have h1 : i = Fin.natAdd m j' := by ext; simp [j', Fin.natAdd]; omega
    rw [h1, Fin.addCases_right]

private theorem vecSum_split {m n : Nat} (w : Fin (m + n) → Nat) :
    vecSum w =
      vecSum (fun i => w (Fin.castAdd n i)) + vecSum (fun j => w (Fin.natAdd m j)) := by
  have h := vecSum_addCases (fun i => w (Fin.castAdd n i)) (fun j => w (Fin.natAdd m j))
  rw [addCases_eta w] at h
  exact h

private theorem polyHom_ext {m n : Nat} {f g : PolyHom m n} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

private theorem pow_le_pow_right_of_pos {a d1 d2 : Nat} (ha : 1 ≤ a) (hd : d1 ≤ d2) :
    a ^ d1 ≤ a ^ d2 := by
  induction hd with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    calc a ^ d1 ≤ a ^ _ := ih
      _ = a ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ _ * a := Nat.mul_le_mul_left _ ha

private theorem pow_le_pow_left' {a b d : Nat} (hab : a ≤ b) : a ^ d ≤ b ^ d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ k ih => exact Nat.mul_le_mul ih hab

private def polyId (n : Nat) : PolyHom n n where
  fn v := v
  polyBound := ⟨1, 1, fun v => by simp⟩

private def polyComp {l m n : Nat} (g : PolyHom m n) (f : PolyHom l m) : PolyHom l n where
  fn v := g.fn (f.fn v)
  polyBound := by
    rcases f.polyBound with ⟨C1, d1, h1⟩
    rcases g.polyBound with ⟨C2, d2, h2⟩
    refine ⟨C2 * (C1 + 1) ^ d2, d1 * d2, fun v => ?_⟩
    have hv1 : vecSum (f.fn v) + 1 ≤ (C1 + 1) * (vecSum v + 1) ^ d1 := by
      have hpos : 1 ≤ (vecSum v + 1) ^ d1 := Nat.one_le_pow d1 _ (Nat.succ_pos _)
      have h := h1 v
      calc vecSum (f.fn v) + 1
          ≤ C1 * (vecSum v + 1) ^ d1 + 1 := Nat.add_le_add_right h 1
        _ ≤ C1 * (vecSum v + 1) ^ d1 + (vecSum v + 1) ^ d1 := Nat.add_le_add_left hpos _
        _ = (C1 + 1) * (vecSum v + 1) ^ d1 := by
          rw [Nat.add_mul, Nat.one_mul]
    calc vecSum (g.fn (f.fn v))
        ≤ C2 * (vecSum (f.fn v) + 1) ^ d2 := h2 (f.fn v)
      _ ≤ C2 * ((C1 + 1) * (vecSum v + 1) ^ d1) ^ d2 :=
          Nat.mul_le_mul_left C2 (pow_le_pow_left' hv1)
      _ = C2 * ((C1 + 1) ^ d2 * ((vecSum v + 1) ^ d1) ^ d2) := by
          rw [Nat.mul_pow]
      _ = (C2 * (C1 + 1) ^ d2) * (vecSum v + 1) ^ (d1 * d2) := by
          rw [Nat.pow_mul, Nat.mul_assoc]

private abbrev polyCat : SmallCat where
  Obj := Nat
  Hom := PolyHom
  id := polyId
  comp := polyComp
  id_comp _ := polyHom_ext rfl
  comp_id _ := polyHom_ext rfl
  comp_assoc _ _ _ := polyHom_ext rfl

private abbrev polyTerm : TerminalObj polyCat where
  obj := 0
  bang m :=
    { fn := fun _ => Fin.elim0
      polyBound := ⟨0, 0, fun _ => Nat.zero_le _⟩ }
  bang_uniq f := by
    apply polyHom_ext
    funext v i
    exact Fin.elim0 i

private abbrev polyProd (m n : Nat) : BinProd polyCat m n where
  obj := m + n
  fst :=
    { fn := fun w i => w (Fin.castAdd n i)
      polyBound := ⟨1, 1, fun w => by
        have hs := vecSum_split w
        simp only [Nat.pow_one, Nat.one_mul]
        omega⟩ }
  snd :=
    { fn := fun w j => w (Fin.natAdd m j)
      polyBound := ⟨1, 1, fun w => by
        have hs := vecSum_split w
        simp only [Nat.pow_one, Nat.one_mul]
        omega⟩ }
  pair {k} f g :=
    { fn := fun v => Fin.addCases (f.fn v) (g.fn v)
      polyBound := by
        rcases f.polyBound with ⟨C1, d1, h1⟩
        rcases g.polyBound with ⟨C2, d2, h2⟩
        refine ⟨C1 + C2, d1 + d2, fun v => ?_⟩
        rw [vecSum_addCases]
        have hp1 : (vecSum v + 1) ^ d1 ≤ (vecSum v + 1) ^ (d1 + d2) :=
          pow_le_pow_right_of_pos (Nat.succ_pos _) (Nat.le_add_right d1 d2)
        have hp2 : (vecSum v + 1) ^ d2 ≤ (vecSum v + 1) ^ (d1 + d2) :=
          pow_le_pow_right_of_pos (Nat.succ_pos _) (Nat.le_add_left d2 d1)
        calc vecSum (f.fn v) + vecSum (g.fn v)
            ≤ C1 * (vecSum v + 1) ^ d1 + C2 * (vecSum v + 1) ^ d2 :=
              Nat.add_le_add (h1 v) (h2 v)
          _ ≤ C1 * (vecSum v + 1) ^ (d1 + d2) + C2 * (vecSum v + 1) ^ (d1 + d2) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
          _ = (C1 + C2) * (vecSum v + 1) ^ (d1 + d2) := (Nat.add_mul _ _ _).symm }
  fst_pair f g := by
    apply polyHom_ext
    funext v i
    exact Fin.addCases_left (m := m) (n := n) (motive := fun _ => Nat) i
  snd_pair f g := by
    apply polyHom_ext
    funext v j
    exact Fin.addCases_right (m := m) (n := n) (motive := fun _ => Nat) j
  pair_uniq f g h hf hg := by
    apply polyHom_ext
    funext v
    have h1 : (fun i => h.fn v (Fin.castAdd n i)) = f.fn v := by
      funext i
      exact congrFun (congrFun (congrArg PolyHom.fn hf) v) i
    have h2 : (fun j => h.fn v (Fin.natAdd m j)) = g.fn v := by
      funext j
      exact congrFun (congrFun (congrArg PolyHom.fn hg) v) j
    rw [← addCases_eta (h.fn v), h1, h2]

private abbrev polyFinProdCat : FinProdCat where
  C := polyCat
  term := polyTerm
  prod := polyProd

private def polyZero : PolyHom 0 1 where
  fn _ _ := 0
  polyBound := ⟨0, 0, fun _ => by simp [vecSum_one]⟩

private def polySucc : PolyHom 1 1 where
  fn v _ := v ⟨0, Nat.zero_lt_one⟩ + 1
  polyBound := ⟨1, 1, fun v => by simp [vecSum_one]⟩

private def polyAdd : PolyHom 2 1 where
  fn v _ := v ⟨0, by omega⟩ + v ⟨1, by omega⟩
  polyBound := ⟨1, 1, fun v => by
    rw [vecSum_one, vecSum_two]
    simp⟩

private def polyMul : PolyHom 2 1 where
  fn v _ := v ⟨0, by omega⟩ * v ⟨1, by omega⟩
  polyBound := ⟨1, 2, fun v => by
    rw [vecSum_one, vecSum_two]
    have h1 : v ⟨0, by omega⟩ ≤ v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + 1 := by omega
    have h2 : v ⟨1, by omega⟩ ≤ v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + 1 := by omega
    calc v ⟨0, by omega⟩ * v ⟨1, by omega⟩
        ≤ (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + 1) *
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + 1) := Nat.mul_le_mul h1 h2
      _ = 1 * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + 1) ^ 2 := by
        simp [Nat.pow_succ]⟩

private def polyArith : InternalArith polyFinProdCat (1 : Nat) polyZero polySucc where
  add := polyAdd
  mul := polyMul
  add_zero := by
    apply polyHom_ext
    funext v i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
    subst hi
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨0, Nat.zero_lt_two⟩ +
      Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨1, Nat.one_lt_two⟩ =
      v ⟨0, Nat.zero_lt_one⟩
    have h0 := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := v) (right := fun _ => 0) ⟨0, Nat.zero_lt_one⟩
    have h1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := v) (right := fun _ => 0) ⟨0, Nat.zero_lt_one⟩
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨0, Nat.zero_lt_two⟩ =
      v ⟨0, Nat.zero_lt_one⟩ at h0
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨1, Nat.one_lt_two⟩ = 0 at h1
    rw [h0, h1, Nat.add_zero]
  add_succ := by
    apply polyHom_ext
    funext v i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
    subst hi
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_two⟩ +
      Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨1, Nat.one_lt_two⟩ =
      v ⟨0, Nat.zero_lt_two⟩ + v ⟨1, Nat.one_lt_two⟩ + 1
    have h0 := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun j => v (Fin.castAdd 1 j))
      (right := fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_one⟩
    have h1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun j => v (Fin.castAdd 1 j))
      (right := fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_one⟩
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_two⟩ =
      v ⟨0, Nat.zero_lt_two⟩ at h0
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨1, Nat.one_lt_two⟩ =
      v ⟨1, Nat.one_lt_two⟩ + 1 at h1
    rw [h0, h1]
    omega
  mul_zero := by
    apply polyHom_ext
    funext v i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
    subst hi
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨0, Nat.zero_lt_two⟩ *
      Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨1, Nat.one_lt_two⟩ = 0
    have h1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := v) (right := fun _ => 0) ⟨0, Nat.zero_lt_one⟩
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat) v (fun _ => 0) ⟨1, Nat.one_lt_two⟩ = 0 at h1
    rw [h1, Nat.mul_zero]
  mul_succ := by
    apply polyHom_ext
    funext v i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
    subst hi
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_two⟩ *
      Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨1, Nat.one_lt_two⟩ =
      Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun _ => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩)
        (fun j => v (Fin.castAdd 1 j)) ⟨0, Nat.zero_lt_two⟩ +
      Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun _ => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩)
        (fun j => v (Fin.castAdd 1 j)) ⟨1, Nat.one_lt_two⟩
    have h0 := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun j => v (Fin.castAdd 1 j))
      (right := fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_one⟩
    have h1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun j => v (Fin.castAdd 1 j))
      (right := fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_one⟩
    have hr0 := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun _ => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩)
      (right := fun j => v (Fin.castAdd 1 j)) ⟨0, Nat.zero_lt_one⟩
    have hr1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun _ => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩)
      (right := fun j => v (Fin.castAdd 1 j)) ⟨0, Nat.zero_lt_one⟩
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨0, Nat.zero_lt_two⟩ =
      v ⟨0, Nat.zero_lt_two⟩ at h0
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun j => v (Fin.castAdd 1 j))
        (fun _ => v (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) ⟨1, Nat.one_lt_two⟩ =
      v ⟨1, Nat.one_lt_two⟩ + 1 at h1
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun _ => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩)
        (fun j => v (Fin.castAdd 1 j)) ⟨0, Nat.zero_lt_two⟩ =
      v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ at hr0
    change Fin.addCases (m := 1) (n := 1) (motive := fun _ => Nat)
        (fun _ => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩)
        (fun j => v (Fin.castAdd 1 j)) ⟨1, Nat.one_lt_two⟩ =
      v ⟨0, Nat.zero_lt_two⟩ at hr1
    rw [h0, h1, hr0, hr1, Nat.mul_succ]

private theorem sq_lt_two_pow (n : Nat) (hn : 5 ≤ n) : n * n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have ihk := ih hk
      have hlin : 2 * k + 1 < k * k := by
        have h1 : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk
        omega
      calc (k + 1) * (k + 1)
          = k * k + (2 * k + 1) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
            omega
        _ < k * k + k * k := Nat.add_lt_add_left hlin _
        _ < 2 ^ k + 2 ^ k := Nat.add_lt_add ihk ihk
        _ = 2 ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.mul_two]
    · have hk4 : k = 4 := by omega
      subst hk4
      decide

private theorem exp_beats_poly (C d : Nat) :
    ∃ y : Nat, C * (y + 3) ^ d < 2 ^ y := by
  let A := (C + 1) * (d + 1)
  let B := (C + 1) * 3
  let n := max 5 (A + B + 1)
  have hn5 : 5 ≤ n := Nat.le_max_left _ _
  have hnAB : A + B + 1 ≤ n := Nat.le_max_right _ _
  have hsq : n * n < 2 ^ n := sq_lt_two_pow n hn5
  have hlin : A * n + B < 2 ^ n := by
    have h1 : B ≤ B * n := Nat.le_mul_of_pos_right B (by omega)
    have h2 : A * n + B * n = (A + B) * n := (Nat.add_mul A B n).symm
    have h3 : (A + B) * n < (A + B + 1) * n :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    have h4 : (A + B + 1) * n ≤ n * n := Nat.mul_le_mul_right n hnAB
    omega
  refine ⟨(d + 1) * n, ?_⟩
  have hprod : (C + 1) * ((d + 1) * n + 3) = A * n + B := by
    dsimp only [A, B]
    rw [Nat.mul_add, Nat.mul_assoc]
  have hlt_all : (C + 1) * ((d + 1) * n + 3) < 2 ^ n := by
    rw [hprod]; exact hlin
  have hC : C < 2 ^ n := by
    have h1 : C + 1 ≤ (C + 1) * ((d + 1) * n + 3) :=
      Nat.le_mul_of_pos_right (C + 1) (by omega)
    omega
  have hy3 : (d + 1) * n + 3 ≤ 2 ^ n := by
    have h1 : (d + 1) * n + 3 ≤ (C + 1) * ((d + 1) * n + 3) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos C)
    omega
  have hpow_pos : 0 < (2 ^ n) ^ d := Nat.pos_of_ne_zero (by
    intro h
    have := Nat.one_le_pow d (2 ^ n) (Nat.one_le_pow n 2 (by omega))
    omega)
  calc C * ((d + 1) * n + 3) ^ d
      ≤ C * (2 ^ n) ^ d := Nat.mul_le_mul_left C (pow_le_pow_left' hy3)
    _ < 2 ^ n * (2 ^ n) ^ d := Nat.mul_lt_mul_of_pos_right hC hpow_pos
    _ = (2 ^ n) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ (n * (d + 1)) := (Nat.pow_mul 2 n (d + 1)).symm
    _ = 2 ^ ((d + 1) * n) := by rw [Nat.mul_comm]

private def vec2 (x y : Nat) : Fin 2 → Nat :=
  fun i => Fin.addCases (m := 1) (n := 1) (fun _ => x) (fun _ => y) i

private theorem vec2_zero (x y : Nat) : vec2 x y ⟨0, by omega⟩ = x :=
  Fin.addCases_left (m := 1) (n := 1) (⟨0, Nat.zero_lt_one⟩ : Fin 1)

private theorem vec2_one (x y : Nat) : vec2 x y ⟨1, by omega⟩ = y :=
  Fin.addCases_right (m := 1) (n := 1) (⟨0, Nat.zero_lt_one⟩ : Fin 1)

private theorem funext_fin2 {f g : Fin 2 → Nat}
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩) : f = g := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem vecSum_vec2 (x y : Nat) : vecSum (vec2 x y) = x + y := by
  rw [vecSum_two, vec2_zero, vec2_one]

private theorem vec2_step_eq (x k : Nat) :
    (fun i => Fin.addCases (m := 1) (n := 1)
      (fun j => vec2 x k (Fin.castAdd 1 j))
      (fun _ => vec2 x k (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) i) =
      vec2 x (k + 1) := by
  apply funext_fin2
  · have h := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun j => vec2 x k (Fin.castAdd 1 j))
      (right := fun _ => vec2 x k (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1)
      ⟨0, Nat.zero_lt_one⟩
    exact h.trans ((vec2_zero x k).trans (vec2_zero x (k + 1)).symm)
  · have h := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
      (left := fun j => vec2 x k (Fin.castAdd 1 j))
      (right := fun _ => vec2 x k (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1)
      ⟨0, Nat.zero_lt_one⟩
    exact h.trans ((congrArg (· + 1) (vec2_one x k)).trans (vec2_one x (k + 1)).symm)

private theorem eval_polyArith_add (A : InternalArith polyFinProdCat (1 : Nat) polyZero polySucc)
    (x y : Nat) : A.add.fn (vec2 x y) ⟨0, Nat.zero_lt_one⟩ = x + y := by
  induction y with
  | zero =>
    have h := congrFun (congrFun (congrArg PolyHom.fn A.add_zero) (fun _ => x)) ⟨0, Nat.zero_lt_one⟩
    exact h
  | succ k ih =>
    have h := congrFun (congrFun (congrArg PolyHom.fn A.add_succ) (vec2 x k)) ⟨0, Nat.zero_lt_one⟩
    change A.add.fn
      (fun i => Fin.addCases (m := 1) (n := 1) (fun j => vec2 x k (Fin.castAdd 1 j))
        (fun _ => vec2 x k (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) i)
      ⟨0, Nat.zero_lt_one⟩ =
      A.add.fn (vec2 x k) ⟨0, Nat.zero_lt_one⟩ + 1 at h
    rw [vec2_step_eq x k, ih] at h
    exact h

private theorem eval_polyArith_mul (A : InternalArith polyFinProdCat (1 : Nat) polyZero polySucc)
    (x y : Nat) : A.mul.fn (vec2 x y) ⟨0, Nat.zero_lt_one⟩ = x * y := by
  induction y with
  | zero =>
    have h := congrFun (congrFun (congrArg PolyHom.fn A.mul_zero) (fun _ => x)) ⟨0, Nat.zero_lt_one⟩
    exact h
  | succ k ih =>
    have h := congrFun (congrFun (congrArg PolyHom.fn A.mul_succ) (vec2 x k)) ⟨0, Nat.zero_lt_one⟩
    have hrhs : (fun i => Fin.addCases (m := 1) (n := 1) (A.mul.fn (vec2 x k))
        (fun j => vec2 x k (Fin.castAdd 1 j)) i) =
        vec2 (x * k) x := by
      apply funext_fin2
      · have h0 := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
          (left := A.mul.fn (vec2 x k)) (right := fun j => vec2 x k (Fin.castAdd 1 j))
          ⟨0, Nat.zero_lt_one⟩
        exact h0.trans (ih.trans (vec2_zero (x * k) x).symm)
      · have h1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
          (left := A.mul.fn (vec2 x k)) (right := fun j => vec2 x k (Fin.castAdd 1 j))
          ⟨0, Nat.zero_lt_one⟩
        exact h1.trans ((vec2_zero x k).trans (vec2_one (x * k) x).symm)
    change A.mul.fn
      (fun i => Fin.addCases (m := 1) (n := 1) (fun j => vec2 x k (Fin.castAdd 1 j))
        (fun _ => vec2 x k (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) i)
      ⟨0, Nat.zero_lt_one⟩ =
      A.add.fn
        (fun i => Fin.addCases (m := 1) (n := 1) (A.mul.fn (vec2 x k))
          (fun j => vec2 x k (Fin.castAdd 1 j)) i)
        ⟨0, Nat.zero_lt_one⟩ at h
    rw [vec2_step_eq x k, hrhs, eval_polyArith_add] at h
    exact h.trans (Nat.mul_succ x k).symm

private theorem no_polyExp (A : InternalArith polyFinProdCat (1 : Nat) polyZero polySucc) :
    ¬ Nonempty (InternalExp polyFinProdCat (1 : Nat) polyZero polySucc A) := by
  rintro ⟨E⟩
  have heval : ∀ y : Nat, E.exp.fn (vec2 2 y) ⟨0, Nat.zero_lt_one⟩ = 2 ^ y := by
    intro y
    induction y with
    | zero =>
      have h := congrFun (congrFun (congrArg PolyHom.fn E.exp_zero) (fun _ => 2))
        ⟨0, Nat.zero_lt_one⟩
      exact h
    | succ k ih =>
      have h := congrFun (congrFun (congrArg PolyHom.fn E.exp_succ) (vec2 2 k))
        ⟨0, Nat.zero_lt_one⟩
      have hrhs : (fun i => Fin.addCases (m := 1) (n := 1) (E.exp.fn (vec2 2 k))
          (fun j => vec2 2 k (Fin.castAdd 1 j)) i) =
          vec2 (2 ^ k) 2 := by
        apply funext_fin2
        · have h0 := Fin.addCases_left (m := 1) (n := 1) (motive := fun _ => Nat)
            (left := E.exp.fn (vec2 2 k)) (right := fun j => vec2 2 k (Fin.castAdd 1 j))
            ⟨0, Nat.zero_lt_one⟩
          exact h0.trans (ih.trans (vec2_zero (2 ^ k) 2).symm)
        · have h1 := Fin.addCases_right (m := 1) (n := 1) (motive := fun _ => Nat)
            (left := E.exp.fn (vec2 2 k)) (right := fun j => vec2 2 k (Fin.castAdd 1 j))
            ⟨0, Nat.zero_lt_one⟩
          exact h1.trans ((vec2_zero 2 k).trans (vec2_one (2 ^ k) 2).symm)
      change E.exp.fn
        (fun i => Fin.addCases (m := 1) (n := 1) (fun j => vec2 2 k (Fin.castAdd 1 j))
          (fun _ => vec2 2 k (Fin.natAdd 1 ⟨0, Nat.zero_lt_one⟩) + 1) i)
        ⟨0, Nat.zero_lt_one⟩ =
        A.mul.fn
          (fun i => Fin.addCases (m := 1) (n := 1) (E.exp.fn (vec2 2 k))
            (fun j => vec2 2 k (Fin.castAdd 1 j)) i)
          ⟨0, Nat.zero_lt_one⟩ at h
      rw [vec2_step_eq 2 k, hrhs, eval_polyArith_mul] at h
      exact h.trans (Nat.pow_succ 2 k).symm
  rcases E.exp.polyBound with ⟨C, d, hbd⟩
  rcases exp_beats_poly C d with ⟨y, hy⟩
  have h1 := hbd (vec2 2 y)
  rw [vecSum_one, heval y, vecSum_vec2] at h1
  have h2 : 2 + y + 1 = y + 3 := by omega
  rw [h2] at h1
  omega

theorem polyCat_witness :
    ∃ (F : FinProdCat)
      (N : F.C.Obj)
      (z : F.C.Hom F.term.obj N)
      (s : F.C.Hom N N)
      (A : InternalArith F N z s),
      z ≠ F.C.comp s z ∧
      (¬ Nonempty (InternalExp F N z s A)) ∧
      (¬ ∃ (P : ParamNNO F) (hN : P.obj = N),
        (hN ▸ P.zero) = z ∧ (hN ▸ P.succ) = s) := by
  refine ⟨polyFinProdCat, (1 : Nat), polyZero, polySucc, polyArith, ?_, no_polyExp polyArith, ?_⟩
  · intro h
    have h0 := congrFun (congrFun (congrArg PolyHom.fn h) Fin.elim0) ⟨0, Nat.zero_lt_one⟩
    change (0 : Nat) = 1 at h0
    omega
  · rintro ⟨P, hN, hz, hs⟩
    rcases paramNNO_arith_and_exp polyFinProdCat P with ⟨A', hE'⟩
    cases P with
    | mk obj zero succ prec prec_zero prec_succ prec_uniq =>
      dsimp only at hN hz hs A' hE'
      subst hN
      subst hz
      subst hs
      exact no_polyExp A' hE'

/-! ## Part 5: Unique Additively-Bounded Recursion in `PolyCat` -/

private def iterStep (m : Nat) (g : PolyHom m 1) (f : PolyHom (m + 1) 1)
    (a : Fin m → Nat) : Nat → Nat
  | 0 => g.fn a ⟨0, Nat.zero_lt_one⟩
  | y + 1 => f.fn (Fin.addCases a (fun _ => iterStep m g f a y)) ⟨0, Nat.zero_lt_one⟩

theorem poly_additive_bounded_rec (m : Nat) (g : PolyHom m 1) (f : PolyHom (m + 1) 1)
    (hf : AdditiveBoundedStep m f) :
    ∃ (h : PolyHom (m + 1) 1),
      (∀ a : Fin m → Nat,
        h.fn (Fin.addCases a (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
          g.fn a ⟨0, Nat.zero_lt_one⟩) ∧
      (∀ (a : Fin m → Nat) (y : Nat),
        h.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ =
          f.fn (Fin.addCases a (fun _ =>
            h.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩))
            ⟨0, Nat.zero_lt_one⟩) ∧
      (∀ (h' : PolyHom (m + 1) 1),
        (∀ a : Fin m → Nat,
          h'.fn (Fin.addCases a (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
            g.fn a ⟨0, Nat.zero_lt_one⟩) →
        (∀ (a : Fin m → Nat) (y : Nat),
          h'.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ =
            f.fn (Fin.addCases a (fun _ =>
              h'.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩))
              ⟨0, Nat.zero_lt_one⟩) →
        h'.fn = h.fn) := by
  rcases g.polyBound with ⟨Cg, dg, hg⟩
  rcases hf with ⟨Cf, df, hfb⟩
  have hstep_bd : ∀ (a : Fin m → Nat) (y : Nat),
      iterStep m g f a y ≤
        Cg * (vecSum a + 1) ^ dg + y * (Cf * (vecSum a + 1) ^ df) := by
    intro a y
    induction y with
    | zero =>
      have h0 := hg a
      rw [vecSum_one] at h0
      simpa [iterStep] using h0
    | succ k ih =>
      have h1 := hfb a (iterStep m g f a k)
      change f.fn (Fin.addCases a (fun _ => iterStep m g f a k)) ⟨0, Nat.zero_lt_one⟩ ≤ _
      calc f.fn (Fin.addCases a (fun _ => iterStep m g f a k)) ⟨0, Nat.zero_lt_one⟩
          ≤ iterStep m g f a k + Cf * (vecSum a + 1) ^ df := h1
        _ ≤ (Cg * (vecSum a + 1) ^ dg + k * (Cf * (vecSum a + 1) ^ df)) +
              Cf * (vecSum a + 1) ^ df := Nat.add_le_add_right ih _
        _ = Cg * (vecSum a + 1) ^ dg + (k + 1) * (Cf * (vecSum a + 1) ^ df) := by
            rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  let h : PolyHom (m + 1) 1 :=
    { fn := fun v _ =>
        iterStep m g f (fun i => v (Fin.castAdd 1 i)) (v (Fin.natAdd m ⟨0, Nat.zero_lt_one⟩))
      polyBound := by
        refine ⟨Cg + Cf, dg + df + 1, fun v => ?_⟩
        rw [vecSum_one]
        let a : Fin m → Nat := fun i => v (Fin.castAdd 1 i)
        let y : Nat := v (Fin.natAdd m ⟨0, Nat.zero_lt_one⟩)
        have hsplit : vecSum v = vecSum a + y := by
          have hs := vecSum_split (m := m) (n := 1) v
          rw [vecSum_one] at hs
          exact hs
        have hbase : vecSum a + 1 ≤ vecSum v + 1 := by omega
        have hy_le : y ≤ vecSum v + 1 := by omega
        have hp1 : (vecSum a + 1) ^ dg ≤ (vecSum v + 1) ^ (dg + df + 1) :=
          Nat.le_trans (pow_le_pow_left' hbase)
            (pow_le_pow_right_of_pos (Nat.succ_pos _) (by omega))
        have hp2 : (vecSum a + 1) ^ df ≤ (vecSum v + 1) ^ (dg + df) :=
          Nat.le_trans (pow_le_pow_left' hbase)
            (pow_le_pow_right_of_pos (Nat.succ_pos _) (by omega))
        have hterm2 : y * (Cf * (vecSum a + 1) ^ df) ≤
            Cf * (vecSum v + 1) ^ (dg + df + 1) := by
          calc y * (Cf * (vecSum a + 1) ^ df)
              = Cf * (y * (vecSum a + 1) ^ df) := by
                rw [Nat.mul_left_comm]
            _ ≤ Cf * ((vecSum v + 1) * (vecSum v + 1) ^ (dg + df)) :=
                Nat.mul_le_mul_left Cf (Nat.mul_le_mul hy_le hp2)
            _ = Cf * (vecSum v + 1) ^ (dg + df + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm (vecSum v + 1)]
        calc iterStep m g f a y
            ≤ Cg * (vecSum a + 1) ^ dg + y * (Cf * (vecSum a + 1) ^ df) := hstep_bd a y
          _ ≤ Cg * (vecSum v + 1) ^ (dg + df + 1) +
                Cf * (vecSum v + 1) ^ (dg + df + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left Cg hp1) hterm2
          _ = (Cg + Cf) * (vecSum v + 1) ^ (dg + df + 1) := (Nat.add_mul _ _ _).symm }
  have h_eval : ∀ (a : Fin m → Nat) (y : Nat),
      h.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩ = iterStep m g f a y := by
    intro a y
    change iterStep m g f
      (fun i => Fin.addCases a (fun _ : Fin 1 => y) (Fin.castAdd 1 i))
      (Fin.addCases a (fun _ : Fin 1 => y) (Fin.natAdd m ⟨0, Nat.zero_lt_one⟩)) =
      iterStep m g f a y
    have h1 : (fun i => Fin.addCases a (fun _ : Fin 1 => y) (Fin.castAdd 1 i)) = a := by
      funext i; exact Fin.addCases_left i
    have h2 : Fin.addCases a (fun _ : Fin 1 => y) (Fin.natAdd m ⟨0, Nat.zero_lt_one⟩) = y :=
      Fin.addCases_right (⟨0, Nat.zero_lt_one⟩ : Fin 1)
    rw [h1, h2]
  refine ⟨h, ?_, ?_, ?_⟩
  · intro a
    rw [h_eval a 0]
    rfl
  · intro a y
    rw [h_eval a (y + 1), h_eval a y]
    rfl
  · intro h' h'0 h's
    have hpoint : ∀ (a : Fin m → Nat) (y : Nat),
        h'.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩ = iterStep m g f a y := by
      intro a y
      induction y with
      | zero => exact h'0 a
      | succ k ih =>
        rw [h's a k, ih]
        rfl
    funext v i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
    subst hi
    let a : Fin m → Nat := fun j => v (Fin.castAdd 1 j)
    let y : Nat := v (Fin.natAdd m ⟨0, Nat.zero_lt_one⟩)
    have hv : v = Fin.addCases a (fun _ : Fin 1 => y) := by
      have h1 := addCases_eta (m := m) (n := 1) v
      have h2 : (fun j : Fin 1 => v (Fin.natAdd m j)) = (fun _ : Fin 1 => y) := by
        funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
        subst hj; rfl
      rw [h2] at h1
      exact h1.symm
    have hEq := hpoint a y
    rw [← hv] at hEq
    have hEq2 := h_eval a y
    rw [← hv] at hEq2
    exact hEq.trans hEq2.symm

end OMA.P_mo_71386

theorem OMA.solution : type_of% @OMA.S_mo_71386.main :=
  ⟨OMA.P_mo_71386.lawvereNNO_unique,
   OMA.P_mo_71386.paramNNO_arith_and_exp,
   OMA.P_mo_71386.nonstandardQ_witness,
   OMA.P_mo_71386.polyCat_witness,
   OMA.P_mo_71386.poly_additive_bounded_rec⟩
