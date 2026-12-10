/-
Copyright 2026 Open Math Agents.
Constructive proof of MathOverflow 141792: Dualizing Complexes.
Source: https://mathoverflow.net/questions/141792/dualizing-complexes
-/

import OMAStatements.S_mo_141792

namespace OMA.P_mo_141792

open OMA.S_mo_141792

/-! ### Section 1: Abelian Group & Direct System Preliminaries -/

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x : A.Carrier, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

private theorem ab_add_right_neg (A : AbGroup) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y),
        A.add_assoc x, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h0 := congrArg (fun z => A.add z (A.neg (A.add x y))) hsum
  rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h0
  exact h0.symm

private theorem ab_neg_neg (A : AbGroup) (x : A.Carrier) :
    A.neg (A.neg x) = x := by
  have h := congrArg (fun z => A.add z x) (A.add_left_neg (A.neg x))
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h
  exact h

private theorem ab_sub_self (A : AbGroup) (x : A.Carrier) :
    abSub A x x = A.zero :=
  ab_add_right_neg A x

private theorem ab_sub_zero (A : AbGroup) (x : A.Carrier) :
    abSub A x A.zero = x := by
  dsimp only [abSub]
  rw [ab_neg_zero, A.add_zero]

private theorem ab_sub_eq_zero_iff (A : AbGroup) (x y : A.Carrier) :
    abSub A x y = A.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => A.add z y) h
    dsimp only [abSub] at h1
    rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact ab_sub_self A y

private theorem abHom_map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub A x y) = abSub B (f.toFun x) (f.toFun y) := by
  dsimp only [abSub]
  rw [f.map_add, f.map_neg]

private theorem ab_sub_add_sub (A : AbGroup) (x y z : A.Carrier) :
    A.add (abSub A x y) (abSub A y z) = abSub A x z := by
  dsimp only [abSub]
  rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_left_neg, A.zero_add]

private theorem sysTrans_refl (S : DirectSystem) (m : Nat) :
    sysTrans S m m (Nat.le_refl m) = idCochainMap (S.obj m) := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold sysTrans
    simp only [↓reduceDIte]

private theorem sysTrans_succ (S : DirectSystem) {m N : Nat} (h : m ≤ N) :
    sysTrans S m (N + 1) (Nat.le_succ_of_le h) = compCochainMap (S.step N) (sysTrans S m N h) := by
  have hne : m ≠ N + 1 := by omega
  change (if heq : m = N + 1 then heq ▸ idCochainMap (S.obj (N + 1))
    else compCochainMap (S.step N) (sysTrans S m N (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ_of_le h) heq)))) =
    compCochainMap (S.step N) (sysTrans S m N h)
  simp only [hne, ↓reduceDIte]

private theorem sysTrans_comp (S : DirectSystem) {m N M : Nat} (h1 : m ≤ N) (h2 : N ≤ M) :
    ∀ (k : Int) (x : ((S.obj m).obj k).Carrier),
      ((sysTrans S N M h2).f k).toFun (((sysTrans S m N h1).f k).toFun x) =
      ((sysTrans S m M (Nat.le_trans h1 h2)).f k).toFun x := by
  induction M with
  | zero =>
    have hm : m = 0 := by omega
    have hN : N = 0 := by omega
    subst hm; subst hN
    intro k x; rfl
  | succ M ih =>
    by_cases hNM : N = M + 1
    · subst hNM
      intro k x
      rw [sysTrans_refl]
      rfl
    · have h2' : N ≤ M := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hNM)
      have h12' : m ≤ M := Nat.le_trans h1 h2'
      intro k x
      rw [sysTrans_succ S h2', sysTrans_succ S h12']
      dsimp only [compCochainMap]
      rw [ih h2' k x]

private theorem directCocone_trans {S : DirectSystem} {L : CochainComplex}
    (c : DirectCocone S L) {m N : Nat} (h : m ≤ N) :
    ∀ (k : Int) (x : ((S.obj m).obj k).Carrier),
      ((c.inj N).f k).toFun (((sysTrans S m N h).f k).toFun x) =
      ((c.inj m).f k).toFun x := by
  induction N with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    intro k x; rfl
  | succ N ih =>
    by_cases hmN : m = N + 1
    · subst hmN
      intro k x
      rw [sysTrans_refl]
      rfl
    · have h' : m ≤ N := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmN)
      intro k x
      rw [sysTrans_succ S h']
      dsimp only [compCochainMap]
      rw [c.comm N k, ih h' k x]

private theorem directSystemMap_trans {S T : DirectSystem}
    (phi : DirectSystemMap S T) {m N : Nat} (h : m ≤ N) :
    ∀ (k : Int) (x : ((S.obj m).obj k).Carrier),
      ((sysTrans T m N h).f k).toFun (((phi.level m).f k).toFun x) =
      ((phi.level N).f k).toFun (((sysTrans S m N h).f k).toFun x) := by
  induction N with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    intro k x; rfl
  | succ N ih =>
    by_cases hmN : m = N + 1
    · subst hmN
      intro k x
      rw [sysTrans_refl, sysTrans_refl]
      rfl
    · have h' : m ≤ N := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmN)
      intro k x
      rw [sysTrans_succ T h', sysTrans_succ S h']
      dsimp only [compCochainMap]
      rw [ih h' k x, phi.comm N k]

/-! ### Section 2: Finite-Rank Free Abelian Groups & Hom-Colimit Commutation -/

private def natSmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (natSmul A n x) x

private theorem natSmul_add (A : AbGroup) (n : Nat) (x y : A.Carrier) :
    natSmul A n (A.add x y) = A.add (natSmul A n x) (natSmul A n y) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    dsimp only [natSmul]
    rw [ih, A.add_assoc, ← A.add_assoc (natSmul A n y), A.add_comm (natSmul A n y),
        A.add_assoc x, ← A.add_assoc]

private theorem natSmul_zero (A : AbGroup) (n : Nat) :
    natSmul A n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [natSmul]
    rw [ih, A.zero_add]

private theorem natSmul_neg (A : AbGroup) (n : Nat) (x : A.Carrier) :
    natSmul A n (A.neg x) = A.neg (natSmul A n x) := by
  induction n with
  | zero => exact (ab_neg_zero A).symm
  | succ n ih =>
    dsimp only [natSmul]
    rw [ih, ab_neg_add]

private theorem natSmul_add_nat (A : AbGroup) (m n : Nat) (x : A.Carrier) :
    natSmul A (m + n) x = A.add (natSmul A m x) (natSmul A n x) := by
  induction n with
  | zero =>
    dsimp only [natSmul]
    rw [Nat.add_zero, A.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    dsimp only [natSmul]
    rw [ih, A.add_assoc]

private theorem abHom_map_natSmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (natSmul A n x) = natSmul B n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    dsimp only [natSmul]
    rw [f.map_add, ih]

private def intSmul (A : AbGroup) : Int → A.Carrier → A.Carrier
  | Int.ofNat n, x => natSmul A n x
  | Int.negSucc n, x => A.neg (natSmul A (n + 1) x)

private theorem intSmul_zero_right (A : AbGroup) (c : Int) :
    intSmul A c A.zero = A.zero := by
  cases c with
  | ofNat n => exact natSmul_zero A n
  | negSucc n =>
    dsimp only [intSmul]
    rw [natSmul_zero, ab_neg_zero]

private theorem intSmul_neg_left (A : AbGroup) (c : Int) (x : A.Carrier) :
    intSmul A (-c) x = A.neg (intSmul A c x) := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ k => rfl
  | negSucc n =>
    change natSmul A (n + 1) x = A.neg (A.neg (natSmul A (n + 1) x))
    exact (ab_neg_neg A _).symm

private theorem intSmul_sub_nat (A : AbGroup) (m n : Nat) (x : A.Carrier) :
    intSmul A ((m : Int) - (n : Int)) x = A.add (natSmul A m x) (A.neg (natSmul A n x)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hsub : ((m : Int) - (n : Int)) = ((m - n : Nat) : Int) := by omega
    rw [hsub]
    change natSmul A (m - n) x = A.add (natSmul A m x) (A.neg (natSmul A n x))
    have hrhs : A.add (natSmul A m x) (A.neg (natSmul A n x)) = natSmul A (m - n) x := by
      have h1 : natSmul A m x = A.add (natSmul A (m - n) x) (natSmul A n x) := by
        rw [← natSmul_add_nat, ← hm]
      rw [h1, A.add_assoc, ab_add_right_neg, A.add_zero]
    exact hrhs.symm
  · have hlt : m < n := Nat.lt_of_not_le h
    have hn : n = m + ((n - m - 1) + 1) := by omega
    have hsub : ((m : Int) - (n : Int)) = Int.negSucc (n - m - 1) := by omega
    rw [hsub]
    dsimp only [intSmul]
    have hrhs : A.add (natSmul A m x) (A.neg (natSmul A n x)) =
        A.neg (natSmul A (n - m - 1 + 1) x) := by
      have h1 : natSmul A n x = A.add (natSmul A m x) (natSmul A (n - m - 1 + 1) x) := by
        rw [← natSmul_add_nat, ← hn]
      rw [h1, ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]
    exact hrhs.symm

private theorem intSmul_add_left (A : AbGroup) (a b : Int) (x : A.Carrier) :
    intSmul A (a + b) x = A.add (intSmul A a x) (intSmul A b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact natSmul_add_nat A m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [h]
      exact intSmul_sub_nat A m (n + 1) x
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [h, intSmul_sub_nat, A.add_comm]
      rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      dsimp only [intSmul]
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, natSmul_add_nat, ab_neg_add]

private theorem abHom_map_intSmul {A B : AbGroup} (f : AbHom A B) (c : Int) (x : A.Carrier) :
    f.toFun (intSmul A c x) = intSmul B c (f.toFun x) := by
  cases c with
  | ofNat n => exact abHom_map_natSmul f n x
  | negSucc n =>
    dsimp only [intSmul]
    rw [f.map_neg, abHom_map_natSmul]

private def finSum (A : AbGroup) : ∀ {r : Nat}, (Fin r → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | r + 1, f => A.add (finSum A (fun j : Fin r => f j.castSucc)) (f (Fin.last r))

private theorem finSum_add (A : AbGroup) {r : Nat} (f g : Fin r → A.Carrier) :
    finSum A (fun j => A.add (f j) (g j)) = A.add (finSum A f) (finSum A g) := by
  induction r with
  | zero => exact (A.zero_add A.zero).symm
  | succ r ih =>
    dsimp only [finSum]
    rw [ih, A.add_assoc, ← A.add_assoc (finSum A (fun j : Fin r => g j.castSucc)),
        A.add_comm (finSum A (fun j : Fin r => g j.castSucc)),
        A.add_assoc (f (Fin.last r)), ← A.add_assoc]

private theorem finSum_zero (A : AbGroup) {r : Nat} :
    finSum A (fun _ : Fin r => A.zero) = A.zero := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [finSum]
    rw [ih, A.zero_add]

private theorem finSum_neg (A : AbGroup) {r : Nat} (f : Fin r → A.Carrier) :
    finSum A (fun j => A.neg (f j)) = A.neg (finSum A f) := by
  induction r with
  | zero => exact (ab_neg_zero A).symm
  | succ r ih =>
    dsimp only [finSum]
    rw [ih, ab_neg_add]

private theorem abHom_map_finSum {A B : AbGroup} (phi : AbHom A B) {r : Nat}
    (f : Fin r → A.Carrier) :
    phi.toFun (finSum A f) = finSum B (fun j => phi.toFun (f j)) := by
  induction r with
  | zero => exact phi.map_zero
  | succ r ih =>
    dsimp only [finSum]
    rw [phi.map_add, ih]

private def stdBasis (r : Nat) (j : Fin r) : (finFreeAb r).Carrier :=
  fun i => if i = j then 1 else 0

private theorem intSmul_int_val (r : Nat) (c : Int) (v : (finFreeAb r).Carrier) (i : Fin r) :
    intSmul (finFreeAb r) c v i = c * v i := by
  have hnat : ∀ (n : Nat), natSmul (finFreeAb r) n v i = Int.ofNat n * v i := by
    intro n
    induction n with
    | zero =>
      change (0 : Int) = 0 * v i
      omega
    | succ n ih =>
      change natSmul (finFreeAb r) n v i + v i = Int.ofNat (n + 1) * v i
      rw [ih]
      have : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
  cases c with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -(natSmul (finFreeAb r) (n + 1) v i) = Int.negSucc n * v i
    rw [hnat (n + 1)]
    have hns : Int.negSucc n = -Int.ofNat (n + 1) := rfl
    rw [hns, Int.neg_mul]

private theorem finFreeAb_decomp (r : Nat) (x : (finFreeAb r).Carrier) :
    x = finSum (finFreeAb r) (fun j => intSmul (finFreeAb r) (x j) (stdBasis r j)) := by
  funext i
  suffices ∀ (m : Nat) (hm : m ≤ r),
      (if i.val < m then x i else 0) =
      finSum (finFreeAb r)
        (fun j : Fin m => intSmul (finFreeAb r) (x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
          (stdBasis r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) i by
    have h := this r (Nat.le_refl r)
    simp only [i.isLt, ↓reduceIte] at h
    exact h
  intro m hm
  induction m with
  | zero =>
    change (if i.val < 0 then x i else 0) = 0
    have h0 : ¬ (i.val < 0) := by omega
    simp only [h0, ↓reduceIte]
  | succ m ih =>
    have hm' : m ≤ r := Nat.le_of_succ_le hm
    change (if i.val < m + 1 then x i else 0) =
      finSum (finFreeAb r)
        (fun j : Fin m => intSmul (finFreeAb r) (x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm'⟩)
          (stdBasis r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm'⟩)) i +
      intSmul (finFreeAb r) (x ⟨m, hm⟩) (stdBasis r ⟨m, hm⟩) i
    rw [← ih hm', intSmul_int_val]
    dsimp only [stdBasis]
    by_cases hlt : i.val < m
    · have hlt1 : i.val < m + 1 := by omega
      have hne : i ≠ ⟨m, hm⟩ := by intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
      simp only [hlt, hlt1, hne, ↓reduceIte, Int.mul_zero, Int.add_zero]
    · by_cases heq : i.val = m
      · have hlt1 : i.val < m + 1 := by omega
        have hi : i = ⟨m, hm⟩ := Fin.ext heq
        simp only [hlt, hlt1, ↓reduceIte]
        rw [hi]
        simp only [↓reduceIte, Int.mul_one, Int.zero_add]
      · have hlt1 : ¬ (i.val < m + 1) := by omega
        have hne : i ≠ ⟨m, hm⟩ := by intro h; exact heq (congrArg Fin.val h)
        simp only [hlt, hlt1, hne, ↓reduceIte, Int.mul_zero, Int.add_zero]

private def mkFinFreeHom (r : Nat) (B : AbGroup) (b : Fin r → B.Carrier) :
    AbHom (finFreeAb r) B where
  toFun := fun x => finSum B (fun j => intSmul B (x j) (b j))
  map_add := fun x y => by
    have h : (fun j => intSmul B ((finFreeAb r).add x y j) (b j)) =
        (fun j => B.add (intSmul B (x j) (b j)) (intSmul B (y j) (b j))) := by
      funext j
      exact intSmul_add_left B (x j) (y j) (b j)
    rw [h, finSum_add]
  map_zero := by
    have h : (fun j : Fin r => intSmul B ((finFreeAb r).zero j) (b j)) =
        (fun _ => B.zero) := rfl
    rw [h, finSum_zero]
  map_neg := fun x => by
    have h : (fun j => intSmul B ((finFreeAb r).neg x j) (b j)) =
        (fun j => B.neg (intSmul B (x j) (b j))) := by
      funext j
      exact intSmul_neg_left B (x j) (b j)
    rw [h, finSum_neg]

private theorem exists_common_stage_fin {r : Nat} (P : Nat → Fin r → Prop)
    (hmono : ∀ {m N : Nat} (j : Fin r), m ≤ N → P m j → P N j)
    (hex : ∀ j : Fin r, ∃ n : Nat, P n j) :
    ∃ N : Nat, ∀ j : Fin r, P N j := by
  induction r with
  | zero => exact ⟨0, fun j => Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨N1, hN1⟩ := ih (fun n j => P n j.castSucc)
      (fun j hle hp => hmono j.castSucc hle hp)
      (fun j => hex j.castSucc)
    obtain ⟨N2, hN2⟩ := hex (Fin.last r)
    refine ⟨max N1 N2, fun j => ?_⟩
    by_cases hlt : j.val < r
    · have hj : j = (⟨j.val, hlt⟩ : Fin r).castSucc := Fin.ext rfl
      rw [hj]
      exact hmono _ (Nat.le_max_left N1 N2) (hN1 ⟨j.val, hlt⟩)
    · have hj : j = Fin.last r := Fin.ext (by change j.val = r; have := j.isLt; omega)
      rw [hj]
      exact hmono _ (Nat.le_max_right N1 N2) hN2

private theorem exists_common_stage_range (len : Nat) (Q : Nat → Nat → Prop)
    (hmono : ∀ {m N d : Nat}, m ≤ N → Q m d → Q N d)
    (hex : ∀ d : Nat, d < len → ∃ n : Nat, Q n d) :
    ∃ N : Nat, ∀ d : Nat, d < len → Q N d := by
  induction len with
  | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ len ih =>
    obtain ⟨N1, hN1⟩ := ih (fun d hd => hex d (Nat.lt_succ_of_lt hd))
    obtain ⟨N2, hN2⟩ := hex len (Nat.lt_succ_self len)
    refine ⟨max N1 N2, fun d hd => ?_⟩
    by_cases hlt : d < len
    · exact hmono (Nat.le_max_left N1 N2) (hN1 d hlt)
    · have hd' : d = len := by omega
      rw [hd']
      exact hmono (Nat.le_max_right N1 N2) hN2

private theorem hom_commutes_with_colimit
    (P : CochainComplex) (S : DirectSystem) (L : CochainComplex) (c : DirectCocone S L)
    (hP : IsBoundedAboveFinFree P)
    (hS : IsUniformlyBoundedBelow S)
    (hc : IsDirectColimit c) :
    IsHomColimit P c := by
  obtain ⟨⟨BP, hBP⟩, hFree⟩ := hP
  obtain ⟨BF, hBF⟩ := hS
  intro k
  let lo : Int := BF - k
  let len : Nat := (BP - lo + 1).toNat
  have hLzero : ∀ (i : Int), i < lo → ∀ z : (L.obj (i + k)).Carrier, z = (L.obj (i + k)).zero := by
    intro i hi z
    obtain ⟨n, x, hx⟩ := (hc (i + k)).1 z
    have hx0 : x = ((S.obj n).obj (i + k)).zero := hBF n (i + k) (by omega) x
    rw [← hx, hx0, ((c.inj n).f (i + k)).map_zero]
  constructor
  · -- Joint surjectivity on degree k
    intro y
    have hex_deg : ∀ d : Nat, d < len →
        ∃ n : Nat, ∃ a : AbHom (P.obj (lo + (d : Int))) ((S.obj n).obj ((lo + (d : Int)) + k)),
          ∀ x : (P.obj (lo + (d : Int))).Carrier,
            ((c.inj n).f ((lo + (d : Int)) + k)).toFun (a.toFun x) =
            (y (lo + (d : Int))).toFun x := by
      intro d _
      let i : Int := lo + (d : Int)
      obtain ⟨r, hr⟩ := hFree i
      have hex_basis : ∀ j : Fin r,
          ∃ n : Nat, ∃ v : ((S.obj n).obj (i + k)).Carrier,
            ((c.inj n).f (i + k)).toFun v = (y i).toFun (hr.symm ▸ stdBasis r j) := by
        intro j
        exact (hc (i + k)).1 ((y i).toFun (hr.symm ▸ stdBasis r j))
      have hmono_basis : ∀ {m N : Nat} (j : Fin r), m ≤ N →
          (∃ v : ((S.obj m).obj (i + k)).Carrier,
            ((c.inj m).f (i + k)).toFun v = (y i).toFun (hr.symm ▸ stdBasis r j)) →
          (∃ v : ((S.obj N).obj (i + k)).Carrier,
            ((c.inj N).f (i + k)).toFun v = (y i).toFun (hr.symm ▸ stdBasis r j)) := by
        intro m N j hle ⟨v, hv⟩
        exact ⟨((sysTrans S m N hle).f (i + k)).toFun v, by rw [directCocone_trans c hle, hv]⟩
      obtain ⟨N, hN⟩ := exists_common_stage_fin
        (fun n j => ∃ v : ((S.obj n).obj (i + k)).Carrier,
          ((c.inj n).f (i + k)).toFun v = (y i).toFun (hr.symm ▸ stdBasis r j))
        hmono_basis hex_basis
      -- Build AbHom from finFreeAb r to (S.obj N).obj (i + k) by induction on r (no Classical.choice!)
      have hbuild : ∀ (m : Nat) (hm : m ≤ r),
          ∃ b : Fin m → ((S.obj N).obj (i + k)).Carrier,
            ∀ j : Fin m,
              ((c.inj N).f (i + k)).toFun (b j) =
              (y i).toFun (hr.symm ▸ stdBasis r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
        | succ m ihm =>
          obtain ⟨b', hb'⟩ := ihm (Nat.le_of_succ_le hm)
          obtain ⟨vLast, hvLast⟩ := hN ⟨m, hm⟩
          refine ⟨fun j => if hlt : j.val < m then b' ⟨j.val, hlt⟩ else vLast, fun j => ?_⟩
          by_cases hlt : j.val < m
          · simp only [hlt, ↓reduceDIte]
            exact hb' ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte]
            have hjeq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin r) = ⟨m, hm⟩ :=
              Fin.ext (by change j.val = m; have := j.isLt; omega)
            rw [hjeq]
            exact hvLast
      obtain ⟨b, hb⟩ := hbuild r (Nat.le_refl r)
      let aFree : AbHom (finFreeAb r) ((S.obj N).obj (i + k)) :=
        mkFinFreeHom r ((S.obj N).obj (i + k)) b
      let a : AbHom (P.obj i) ((S.obj N).obj (i + k)) := hr.symm ▸ aFree
      refine ⟨N, a, fun x => ?_⟩
      -- Prove equality by transporting along hr : P.obj i = finFreeAb r
      have hcomp : ∀ (A : AbGroup) (heq : A = finFreeAb r)
          (fL : AbHom A (L.obj (i + k)))
          (hb' : ∀ j : Fin r,
            ((c.inj N).f (i + k)).toFun (b j) = fL.toFun (heq.symm ▸ stdBasis r j))
          (z : A.Carrier),
          ((c.inj N).f (i + k)).toFun ((heq.symm ▸ aFree).toFun z) = fL.toFun z := by
        intro A heq fL hb' z
        subst heq
        dsimp only [aFree, mkFinFreeHom]
        rw [abHom_map_finSum]
        have hrhs : fL.toFun z =
            finSum (L.obj (i + k)) (fun j => intSmul (L.obj (i + k)) (z j) (fL.toFun (stdBasis r j))) := by
          have hz := congrArg fL.toFun (finFreeAb_decomp r z)
          rw [abHom_map_finSum] at hz
          have hf : (fun j => fL.toFun (intSmul (finFreeAb r) (z j) (stdBasis r j))) =
              (fun j => intSmul (L.obj (i + k)) (z j) (fL.toFun (stdBasis r j))) := by
            funext j; exact abHom_map_intSmul fL (z j) (stdBasis r j)
          rw [hf] at hz
          exact hz
        rw [hrhs]
        congr 1
        funext j
        rw [abHom_map_intSmul, hb' j]
      exact hcomp (P.obj i) hr (y i) hb x
    have hmono_deg : ∀ {m N d : Nat}, m ≤ N →
        (∃ a : AbHom (P.obj (lo + (d : Int))) ((S.obj m).obj ((lo + (d : Int)) + k)),
          ∀ x : (P.obj (lo + (d : Int))).Carrier,
            ((c.inj m).f ((lo + (d : Int)) + k)).toFun (a.toFun x) =
            (y (lo + (d : Int))).toFun x) →
        (∃ a : AbHom (P.obj (lo + (d : Int))) ((S.obj N).obj ((lo + (d : Int)) + k)),
          ∀ x : (P.obj (lo + (d : Int))).Carrier,
            ((c.inj N).f ((lo + (d : Int)) + k)).toFun (a.toFun x) =
            (y (lo + (d : Int))).toFun x) := by
      intro m N d hle ⟨a, ha⟩
      refine ⟨{
        toFun := fun x => ((sysTrans S m N hle).f ((lo + (d : Int)) + k)).toFun (a.toFun x)
        map_add := fun u v => by rw [a.map_add, ((sysTrans S m N hle).f _).map_add]
        map_zero := by rw [a.map_zero, ((sysTrans S m N hle).f _).map_zero]
        map_neg := fun u => by rw [a.map_neg, ((sysTrans S m N hle).f _).map_neg]
      }, fun x => ?_⟩
      rw [directCocone_trans c hle, ha x]
    obtain ⟨N, hN⟩ := exists_common_stage_range len
      (fun n d => ∃ a : AbHom (P.obj (lo + (d : Int))) ((S.obj n).obj ((lo + (d : Int)) + k)),
        ∀ x : (P.obj (lo + (d : Int))).Carrier,
          ((c.inj n).f ((lo + (d : Int)) + k)).toFun (a.toFun x) =
          (y (lo + (d : Int))).toFun x)
      hmono_deg hex_deg
    -- Assemble finite array of lifts for d < len by induction on len (no Classical.choice!)
    have hbuild_range : ∀ (m : Nat) (hm : m ≤ len),
        ∃ arr : ∀ (d : Nat), d < m →
            AbHom (P.obj (lo + (d : Int))) ((S.obj N).obj ((lo + (d : Int)) + k)),
          ∀ (d : Nat) (hd : d < m) (x : (P.obj (lo + (d : Int))).Carrier),
            ((c.inj N).f ((lo + (d : Int)) + k)).toFun ((arr d hd).toFun x) =
            (y (lo + (d : Int))).toFun x := by
      intro m hm
      induction m with
      | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        obtain ⟨arr', harr'⟩ := ihm (Nat.le_of_succ_le hm)
        obtain ⟨aLast, haLast⟩ := hN m hm
        refine ⟨fun d hd =>
          if hlt : d < m then arr' d hlt
          else
            have hdm : d = m := by omega
            hdm ▸ aLast,
          fun d hd x => ?_⟩
        by_cases hlt : d < m
        · simp only [hlt, ↓reduceDIte]
          exact harr' d hlt x
        · simp only [hlt, ↓reduceDIte]
          have hdm : d = m := by omega
          subst hdm
          exact haLast x
    obtain ⟨arr, harr⟩ := hbuild_range len (Nat.le_refl len)
    let xLift : (homObj P (S.obj N) k).Carrier := fun i =>
      if hge : lo ≤ i then
        if hlt : (i - lo).toNat < len then
          have hi : lo + ((i - lo).toNat : Int) = i := by omega
          hi ▸ arr (i - lo).toNat hlt
        else
          (homObj P (S.obj N) k).zero i
      else
        (homObj P (S.obj N) k).zero i
    refine ⟨N, xLift, funext fun i => ?_⟩
    apply abHom_ext
    intro z
    by_cases hge : lo ≤ i
    · by_cases hlt : (i - lo).toNat < len
      · dsimp only [homPostCompObj, xLift]
        simp only [hge, hlt, ↓reduceDIte]
        have hi : lo + ((i - lo).toNat : Int) = i := by omega
        have hstep : ∀ (j : Int) (hj : lo + ((i - lo).toNat : Int) = j)
            (z' : (P.obj j).Carrier),
            ((c.inj N).f (j + k)).toFun ((hj ▸ arr (i - lo).toNat hlt).toFun z') =
            (y j).toFun z' := by
          intro j hj z'
          subst hj
          exact harr (i - lo).toNat hlt z'
        exact hstep i hi z
      · have hgt : BP < i := by omega
        have hz0 : z = (P.obj i).zero := hBP i hgt z
        rw [hz0]
        dsimp only [homPostCompObj, xLift]
        simp only [hge, hlt, ↓reduceDIte]
        change ((c.inj N).f (i + k)).toFun ((S.obj N).obj (i + k)).zero = (y i).toFun (P.obj i).zero
        rw [((c.inj N).f (i + k)).map_zero, (y i).map_zero]
    · have hlt_lo : i < lo := by omega
      exact (hLzero i hlt_lo _).trans (hLzero i hlt_lo _).symm
  · -- Kernel exactness on degree k
    intro n x hx0
    have hex_deg : ∀ d : Nat, d < len →
        ∃ N : Nat, ∃ h : n ≤ N,
          ∀ z : (P.obj (lo + (d : Int))).Carrier,
            ((sysTrans S n N h).f ((lo + (d : Int)) + k)).toFun ((x (lo + (d : Int))).toFun z) =
            ((S.obj N).obj ((lo + (d : Int)) + k)).zero := by
      intro d _
      let i : Int := lo + (d : Int)
      obtain ⟨r, hr⟩ := hFree i
      have hex_basis : ∀ j : Fin r,
          ∃ N : Nat, ∃ h : n ≤ N,
            ((sysTrans S n N h).f (i + k)).toFun ((x i).toFun (hr.symm ▸ stdBasis r j)) =
            ((S.obj N).obj (i + k)).zero := by
        intro j
        have hcz : ((c.inj n).f (i + k)).toFun ((x i).toFun (hr.symm ▸ stdBasis r j)) =
            (L.obj (i + k)).zero := by
          have hi_eq := congrFun hx0 i
          have hz_eq := congrArg (fun f => f.toFun (hr.symm ▸ stdBasis r j)) hi_eq
          exact hz_eq
        exact (hc (i + k)).2 n ((x i).toFun (hr.symm ▸ stdBasis r j)) hcz
      have hmono_basis : ∀ {m N : Nat} (j : Fin r), m ≤ N →
          (∃ h : n ≤ m,
            ((sysTrans S n m h).f (i + k)).toFun ((x i).toFun (hr.symm ▸ stdBasis r j)) =
            ((S.obj m).obj (i + k)).zero) →
          (∃ h : n ≤ N,
            ((sysTrans S n N h).f (i + k)).toFun ((x i).toFun (hr.symm ▸ stdBasis r j)) =
            ((S.obj N).obj (i + k)).zero) := by
        intro m N j hle ⟨hnm, hm0⟩
        refine ⟨Nat.le_trans hnm hle, ?_⟩
        rw [← sysTrans_comp S hnm hle, hm0, ((sysTrans S m N hle).f (i + k)).map_zero]
      obtain ⟨N0, hN0⟩ := exists_common_stage_fin
        (fun m j => ∃ h : n ≤ m,
          ((sysTrans S n m h).f (i + k)).toFun ((x i).toFun (hr.symm ▸ stdBasis r j)) =
          ((S.obj m).obj (i + k)).zero)
        hmono_basis hex_basis
      let N : Nat := max n N0
      have hnN : n ≤ N := Nat.le_max_left n N0
      refine ⟨N, hnN, fun z => ?_⟩
      have hbasisN : ∀ j : Fin r,
          ((sysTrans S n N hnN).f (i + k)).toFun ((x i).toFun (hr.symm ▸ stdBasis r j)) =
          ((S.obj N).obj (i + k)).zero := by
        intro j
        obtain ⟨hnm, hm0⟩ := hN0 j
        have hle : N0 ≤ N := Nat.le_max_right n N0
        rw [← sysTrans_comp S hnm hle, hm0, ((sysTrans S N0 N hle).f (i + k)).map_zero]
      have hcomp : ∀ (A : AbGroup) (heq : A = finFreeAb r)
          (fS : AbHom A ((S.obj n).obj (i + k)))
          (hb' : ∀ j : Fin r,
            ((sysTrans S n N hnN).f (i + k)).toFun (fS.toFun (heq.symm ▸ stdBasis r j)) =
            ((S.obj N).obj (i + k)).zero)
          (w : A.Carrier),
          ((sysTrans S n N hnN).f (i + k)).toFun (fS.toFun w) =
          ((S.obj N).obj (i + k)).zero := by
        intro A heq fS hb' w
        subst heq
        have hw := congrArg (fun u => ((sysTrans S n N hnN).f (i + k)).toFun (fS.toFun u)) (finFreeAb_decomp r w)
        rw [hw, abHom_map_finSum, abHom_map_finSum]
        have hz : (fun j => ((sysTrans S n N hnN).f (i + k)).toFun
            (fS.toFun (intSmul (finFreeAb r) (w j) (stdBasis r j)))) =
            (fun _ => ((S.obj N).obj (i + k)).zero) := by
          funext j
          rw [abHom_map_intSmul, abHom_map_intSmul, hb' j, intSmul_zero_right]
        rw [hz, finSum_zero]
      exact hcomp (P.obj i) hr (x i) hbasisN z
    have hmono_deg : ∀ {m N d : Nat}, m ≤ N →
        (∃ h : n ≤ m,
          ∀ z : (P.obj (lo + (d : Int))).Carrier,
            ((sysTrans S n m h).f ((lo + (d : Int)) + k)).toFun ((x (lo + (d : Int))).toFun z) =
            ((S.obj m).obj ((lo + (d : Int)) + k)).zero) →
        (∃ h : n ≤ N,
          ∀ z : (P.obj (lo + (d : Int))).Carrier,
            ((sysTrans S n N h).f ((lo + (d : Int)) + k)).toFun ((x (lo + (d : Int))).toFun z) =
            ((S.obj N).obj ((lo + (d : Int)) + k)).zero) := by
      intro m N d hle ⟨hnm, hm0⟩
      refine ⟨Nat.le_trans hnm hle, fun z => ?_⟩
      rw [← sysTrans_comp S hnm hle, hm0 z, ((sysTrans S m N hle).f _).map_zero]
    obtain ⟨N0, hN0⟩ := exists_common_stage_range len
      (fun m d => ∃ h : n ≤ m,
        ∀ z : (P.obj (lo + (d : Int))).Carrier,
          ((sysTrans S n m h).f ((lo + (d : Int)) + k)).toFun ((x (lo + (d : Int))).toFun z) =
          ((S.obj m).obj ((lo + (d : Int)) + k)).zero)
      hmono_deg hex_deg
    let N : Nat := max n N0
    have hnN : n ≤ N := Nat.le_max_left n N0
    refine ⟨N, hnN, funext fun i => ?_⟩
    apply abHom_ext
    intro z
    by_cases hge : lo ≤ i
    · by_cases hlt : (i - lo).toNat < len
      · obtain ⟨hnm, hm0⟩ := hN0 (i - lo).toNat hlt
        have hle : N0 ≤ N := Nat.le_max_right n N0
        have hi : lo + ((i - lo).toNat : Int) = i := by omega
        have hstep : ∀ (j : Int) (hj : lo + ((i - lo).toNat : Int) = j)
            (w : (P.obj j).Carrier),
            ((sysTrans S n N hnN).f (j + k)).toFun ((x j).toFun w) =
            ((S.obj N).obj (j + k)).zero := by
          intro j hj w
          subst hj
          rw [← sysTrans_comp S hnm hle, hm0 w, ((sysTrans S N0 N hle).f _).map_zero]
        exact hstep i hi z
      · have hgt : BP < i := by omega
        have hz0 : z = (P.obj i).zero := hBP i hgt z
        rw [hz0]
        dsimp only [homPostCompObj, homObj]
        rw [(x i).map_zero, ((sysTrans S n N hnN).f (i + k)).map_zero]
    · exact hBF N (i + k) (by omega) _

/-! ### Section 3: Exactness of Filtered Colimits, 2-out-of-3, and Local Duality Two-Square Descent -/

private theorem colimit_preserves_qiso
    {S T : DirectSystem} {LS LT : CochainComplex}
    (cS : DirectCocone S LS) (cT : DirectCocone T LT)
    (phi : DirectSystemMap S T) (Phi : CochainMap LS LT)
    (hS : IsDirectColimit cS) (hT : IsDirectColimit cT)
    (hPhi : IsColimitMap cS cT phi Phi)
    (hQ : ∀ n : Nat, IsQuasiIso (phi.level n)) :
    IsQuasiIso Phi := by
  intro n
  constructor
  · -- Injectivity on H^(n+1)
    intro x hdx ⟨u, hdu⟩
    obtain ⟨m1, x1, hx1⟩ := (hS (n + 1)).1 x
    obtain ⟨m2, u2, hu2⟩ := (hT n).1 u
    have hdx1_lim : ((cS.inj m1).f (n + 1 + 1)).toFun (((S.obj m1).d (n + 1)).toFun x1) =
        (LS.obj (n + 1 + 1)).zero := by
      rw [← (cS.inj m1).comm, hx1, hdx]
    obtain ⟨m3, hm13, hdx3⟩ := (hS (n + 1 + 1)).2 m1 (((S.obj m1).d (n + 1)).toFun x1) hdx1_lim
    let m4 : Nat := max m3 m2
    have hm14 : m1 ≤ m4 := Nat.le_trans hm13 (Nat.le_max_left m3 m2)
    have hm34 : m3 ≤ m4 := Nat.le_max_left m3 m2
    have hm24 : m2 ≤ m4 := Nat.le_max_right m3 m2
    let x4 := ((sysTrans S m1 m4 hm14).f (n + 1)).toFun x1
    let u4 := ((sysTrans T m2 m4 hm24).f n).toFun u2
    have hdx4 : ((S.obj m4).d (n + 1)).toFun x4 = ((S.obj m4).obj (n + 1 + 1)).zero := by
      dsimp only [x4]
      rw [(sysTrans S m1 m4 hm14).comm, ← sysTrans_comp S hm13 hm34, hdx3,
          ((sysTrans S m3 m4 hm34).f (n + 1 + 1)).map_zero]
    have hdiff_lim : ((cT.inj m4).f (n + 1)).toFun
        (abSub ((T.obj m4).obj (n + 1)) (((T.obj m4).d n).toFun u4) (((phi.level m4).f (n + 1)).toFun x4)) =
        (LT.obj (n + 1)).zero := by
      rw [abHom_map_sub, ← (cT.inj m4).comm, directCocone_trans cT hm24, hu2, hdu,
          ← hPhi m4 (n + 1) x4, directCocone_trans cS hm14, hx1, ab_sub_self]
    obtain ⟨N, hm4N, hdiffN⟩ := (hT (n + 1)).2 m4 _ hdiff_lim
    let xN := ((sysTrans S m4 N hm4N).f (n + 1)).toFun x4
    let uN := ((sysTrans T m4 N hm4N).f n).toFun u4
    have hdxN : ((S.obj N).d (n + 1)).toFun xN = ((S.obj N).obj (n + 1 + 1)).zero := by
      dsimp only [xN]
      rw [(sysTrans S m4 N hm4N).comm, hdx4, ((sysTrans S m4 N hm4N).f (n + 1 + 1)).map_zero]
    have hduN : ((T.obj N).d n).toFun uN = ((phi.level N).f (n + 1)).toFun xN := by
      rw [abHom_map_sub, ← (sysTrans T m4 N hm4N).comm, directSystemMap_trans phi hm4N] at hdiffN
      exact (ab_sub_eq_zero_iff ((T.obj N).obj (n + 1)) _ _).mp hdiffN
    obtain ⟨vN, hdvN⟩ := (hQ N n).1 xN hdxN ⟨uN, hduN⟩
    refine ⟨((cS.inj N).f n).toFun vN, ?_⟩
    rw [(cS.inj N).comm, hdvN, directCocone_trans cS hm4N, directCocone_trans cS hm14, hx1]
  · -- Surjectivity on H^(n+1)
    intro y hdy
    obtain ⟨m1, y1, hy1⟩ := (hT (n + 1)).1 y
    have hdy1_lim : ((cT.inj m1).f (n + 1 + 1)).toFun (((T.obj m1).d (n + 1)).toFun y1) =
        (LT.obj (n + 1 + 1)).zero := by
      rw [← (cT.inj m1).comm, hy1, hdy]
    obtain ⟨N, hm1N, hdyN⟩ := (hT (n + 1 + 1)).2 m1 (((T.obj m1).d (n + 1)).toFun y1) hdy1_lim
    let yN := ((sysTrans T m1 N hm1N).f (n + 1)).toFun y1
    have hdyN' : ((T.obj N).d (n + 1)).toFun yN = ((T.obj N).obj (n + 1 + 1)).zero := by
      dsimp only [yN]
      rw [(sysTrans T m1 N hm1N).comm, hdyN]
    obtain ⟨xN, uN, hdxN, hduN⟩ := (hQ N n).2 yN hdyN'
    refine ⟨((cS.inj N).f (n + 1)).toFun xN, ((cT.inj N).f n).toFun uN, ?_, ?_⟩
    · rw [(cS.inj N).comm, hdxN, ((cS.inj N).f (n + 1 + 1)).map_zero]
    · rw [(cT.inj N).comm, hduN, abHom_map_sub, directCocone_trans cT hm1N, hy1, hPhi N (n + 1) xN]

private theorem qiso_of_comp_left {C D E : CochainComplex}
    (g : CochainMap D E) (f : CochainMap C D)
    (hgf : IsQuasiIso (compCochainMap g f)) (hg : IsQuasiIso g) :
    IsQuasiIso f := by
  intro n
  constructor
  · intro x hdx ⟨u, hdu⟩
    refine (hgf n).1 x hdx ⟨(g.f n).toFun u, ?_⟩
    rw [g.comm, hdu]
    rfl
  · intro y hdy
    have hdgy : (E.d (n + 1)).toFun ((g.f (n + 1)).toFun y) = (E.obj (n + 1 + 1)).zero := by
      rw [g.comm, hdy, (g.f (n + 1 + 1)).map_zero]
    obtain ⟨x, w, hdx, hdw⟩ := (hgf n).2 ((g.f (n + 1)).toFun y) hdgy
    have hdiff_cyc : (D.d (n + 1)).toFun (abSub (D.obj (n + 1)) y ((f.f (n + 1)).toFun x)) =
        (D.obj (n + 1 + 1)).zero := by
      rw [abHom_map_sub, hdy, f.comm, hdx, (f.f (n + 1 + 1)).map_zero, ab_sub_self]
    have hgdiff : (E.d n).toFun w =
        (g.f (n + 1)).toFun (abSub (D.obj (n + 1)) y ((f.f (n + 1)).toFun x)) := by
      rw [abHom_map_sub]
      exact hdw
    obtain ⟨u, hdu⟩ := (hg n).1 _ hdiff_cyc ⟨w, hgdiff⟩
    exact ⟨x, u, hdx, hdu⟩

private theorem isDirectColimit_transport
    (P : CochainComplex) (S3 : DirectSystem) (L3 : CochainComplex) (c3 : DirectCocone S3 L3)
    (Hsys : DirectSystem) (HL : CochainComplex) (cH : DirectCocone Hsys HL)
    (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
    (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k))
    (hHom : IsHomColimit P c3)
    (heH : ∀ (n : Nat) (k : Int),
      (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
      (∀ y, ∃ x, (eH n k).toFun x = y))
    (heHL : ∀ k : Int,
      (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
      (∀ y, ∃ x, (eHL k).toFun x = y))
    (hStep : ∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
      (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
      (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x))
    (hInj : ∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
      (eHL k).toFun (((cH.inj n).f k).toFun x) =
      (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x)) :
    IsDirectColimit cH := by
  have hTrans : ∀ {m N : Nat} (h : m ≤ N) (k : Int) (x : ((Hsys.obj m).obj k).Carrier),
      (eH N k).toFun (((sysTrans Hsys m N h).f k).toFun x) =
      (homPostCompObj P (sysTrans S3 m N h) k).toFun ((eH m k).toFun x) := by
    intro m N h
    induction N with
    | zero =>
      have hm : m = 0 := by omega
      subst hm
      intro k x
      apply funext; intro i; apply abHom_ext; intro z; rfl
    | succ N ih =>
      by_cases hmN : m = N + 1
      · subst hmN
        intro k x
        rw [sysTrans_refl, sysTrans_refl]
        apply funext; intro i; apply abHom_ext; intro z; rfl
      · have h' : m ≤ N := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmN)
        intro k x
        rw [sysTrans_succ Hsys h', sysTrans_succ S3 h']
        dsimp only [compCochainMap]
        rw [hStep N k, ih h' k x]
        rfl
  intro k
  constructor
  · intro y
    obtain ⟨n, a, ha⟩ := (hHom k).1 ((eHL k).toFun y)
    obtain ⟨x, hx⟩ := (heH n k).2 a
    refine ⟨n, x, (heHL k).1 _ _ ?_⟩
    rw [hInj n k x, hx, ha]
  · intro n x hx0
    have ha0 : (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x) = (homObj P L3 k).zero := by
      rw [← hInj n k x, hx0, (eHL k).map_zero]
    obtain ⟨N, h, hN0⟩ := (hHom k).2 n ((eH n k).toFun x) ha0
    refine ⟨N, h, (heH N k).1 _ _ ?_⟩
    rw [hTrans h k x, hN0, (eH N k).map_zero]

private theorem local_duality_two_square
    (P : CochainComplex)
    (S1 S2 S3 : DirectSystem)
    (L1 L2 L2lim L3 : CochainComplex)
    (c1 : DirectCocone S1 L1)
    (c2 : DirectCocone S2 L2)
    (c2lim : DirectCocone S2 L2lim)
    (c3 : DirectCocone S3 L3)
    (f : DirectSystemMap S1 S2)
    (g : CochainMap L1 L2)
    (qlim : CochainMap L2lim L2)
    (Hsys : DirectSystem) (HL : CochainComplex)
    (cH : DirectCocone Hsys HL)
    (u : DirectSystemMap S2 Hsys)
    (v : CochainMap L2 HL)
    (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
    (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k))
    (hP : IsBoundedAboveFinFree P)
    (hS3 : IsUniformlyBoundedBelow S3)
    (hc1 : IsDirectColimit c1)
    (hc2lim : IsDirectColimit c2lim)
    (hc3 : IsDirectColimit c3)
    (heH : ∀ (n : Nat) (k : Int),
      (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
      (∀ y, ∃ x, (eH n k).toFun x = y))
    (heHL : ∀ k : Int,
      (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
      (∀ y, ∃ x, (eHL k).toFun x = y))
    (hStep : ∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
      (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
      (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x))
    (hInj : ∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
      (eHL k).toFun (((cH.inj n).f k).toFun x) =
      (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x))
    (hQlim : ∀ (n : Nat) (k : Int) (x : ((S2.obj n).obj k).Carrier),
      (qlim.f k).toFun (((c2lim.inj n).f k).toFun x) = ((c2.inj n).f k).toFun x)
    (hSq1 : IsColimitMap c1 c2 f g)
    (hSq2 : IsColimitMap c2 cH u v)
    (hfQ : ∀ n : Nat, IsQuasiIso (f.level n))
    (huQ : ∀ n : Nat, IsQuasiIso (u.level n))
    (hvQ : IsQuasiIso v) :
    IsQuasiIso qlim ∧ IsQuasiIso g := by
  have hHom : IsHomColimit P c3 := hom_commutes_with_colimit P S3 L3 c3 hP hS3 hc3
  have hcH : IsDirectColimit cH :=
    isDirectColimit_transport P S3 L3 c3 Hsys HL cH eH eHL hHom heH heHL hStep hInj
  have hvqMap : IsColimitMap c2lim cH u (compCochainMap v qlim) := by
    intro n k x
    dsimp only [compCochainMap]
    rw [hQlim n k x, hSq2 n k x]
  have hvqQ : IsQuasiIso (compCochainMap v qlim) :=
    colimit_preserves_qiso c2lim cH u (compCochainMap v qlim) hc2lim hcH hvqMap huQ
  have hqlimQ : IsQuasiIso qlim := qiso_of_comp_left v qlim hvqQ hvQ
  refine ⟨hqlimQ, ?_⟩
  -- Deduce IsQuasiIso g from IsQuasiIso qlim, hc1, hc2lim, hSq1, and hfQ
  intro n
  constructor
  · -- Injectivity of g on H^(n+1)
    intro x hdx ⟨w, hdw⟩
    obtain ⟨m1, x1, hx1⟩ := (hc1 (n + 1)).1 x
    have hdx1_lim : ((c1.inj m1).f (n + 1 + 1)).toFun (((S1.obj m1).d (n + 1)).toFun x1) =
        (L1.obj (n + 1 + 1)).zero := by
      rw [← (c1.inj m1).comm, hx1, hdx]
    obtain ⟨m2, hm12, hdx2⟩ := (hc1 (n + 1 + 1)).2 m1 _ hdx1_lim
    let x2 := ((sysTrans S1 m1 m2 hm12).f (n + 1)).toFun x1
    have hdx2' : ((S1.obj m2).d (n + 1)).toFun x2 = ((S1.obj m2).obj (n + 1 + 1)).zero := by
      dsimp only [x2]
      rw [(sysTrans S1 m1 m2 hm12).comm, hdx2]
    let z : (L2lim.obj (n + 1)).Carrier := ((c2lim.inj m2).f (n + 1)).toFun (((f.level m2).f (n + 1)).toFun x2)
    have hdz : (L2lim.d (n + 1)).toFun z = (L2lim.obj (n + 1 + 1)).zero := by
      dsimp only [z]
      rw [(c2lim.inj m2).comm, (f.level m2).comm, hdx2',
          ((f.level m2).f (n + 1 + 1)).map_zero, ((c2lim.inj m2).f (n + 1 + 1)).map_zero]
    have hqz : (qlim.f (n + 1)).toFun z = (g.f (n + 1)).toFun x := by
      dsimp only [z]
      rw [hQlim m2 (n + 1), ← hSq1 m2 (n + 1), directCocone_trans c1 hm12, hx1]
    obtain ⟨b, hdb⟩ := (hqlimQ n).1 z hdz ⟨w, hdw.trans hqz.symm⟩
    obtain ⟨m3, b3, hb3⟩ := (hc2lim n).1 b
    let m4 : Nat := max m2 m3
    have hm24 : m2 ≤ m4 := Nat.le_max_left m2 m3
    have hm34 : m3 ≤ m4 := Nat.le_max_right m2 m3
    let x4 := ((sysTrans S1 m2 m4 hm24).f (n + 1)).toFun x2
    let b4 := ((sysTrans S2 m3 m4 hm34).f n).toFun b3
    have hdiff_lim : ((c2lim.inj m4).f (n + 1)).toFun
        (abSub ((S2.obj m4).obj (n + 1)) (((S2.obj m4).d n).toFun b4) (((f.level m4).f (n + 1)).toFun x4)) =
        (L2lim.obj (n + 1)).zero := by
      rw [abHom_map_sub, ← (c2lim.inj m4).comm, directCocone_trans c2lim hm34, hb3, hdb,
          ← directSystemMap_trans f hm24, directCocone_trans c2lim hm24]
      exact ab_sub_self (L2lim.obj (n + 1)) z
    obtain ⟨N, hm4N, hdiffN⟩ := (hc2lim (n + 1)).2 m4 _ hdiff_lim
    let xN := ((sysTrans S1 m4 N hm4N).f (n + 1)).toFun x4
    let bN := ((sysTrans S2 m4 N hm4N).f n).toFun b4
    have hdxN : ((S1.obj N).d (n + 1)).toFun xN = ((S1.obj N).obj (n + 1 + 1)).zero := by
      dsimp only [xN, x4]
      rw [(sysTrans S1 m4 N hm4N).comm, (sysTrans S1 m2 m4 hm24).comm, hdx2',
          ((sysTrans S1 m2 m4 hm24).f (n + 1 + 1)).map_zero,
          ((sysTrans S1 m4 N hm4N).f (n + 1 + 1)).map_zero]
    have hdbN : ((S2.obj N).d n).toFun bN = ((f.level N).f (n + 1)).toFun xN := by
      rw [abHom_map_sub, ← (sysTrans S2 m4 N hm4N).comm, directSystemMap_trans f hm4N] at hdiffN
      exact (ab_sub_eq_zero_iff ((S2.obj N).obj (n + 1)) _ _).mp hdiffN
    obtain ⟨vN, hdvN⟩ := (hfQ N n).1 xN hdxN ⟨bN, hdbN⟩
    refine ⟨((c1.inj N).f n).toFun vN, ?_⟩
    rw [(c1.inj N).comm, hdvN, directCocone_trans c1 hm4N, directCocone_trans c1 hm24,
        directCocone_trans c1 hm12, hx1]
  · -- Surjectivity of g on H^(n+1)
    intro y hdy
    obtain ⟨z, u1, hdz, hdu1⟩ := (hqlimQ n).2 y hdy
    obtain ⟨m1, z1, hz1⟩ := (hc2lim (n + 1)).1 z
    have hdz1_lim : ((c2lim.inj m1).f (n + 1 + 1)).toFun (((S2.obj m1).d (n + 1)).toFun z1) =
        (L2lim.obj (n + 1 + 1)).zero := by
      rw [← (c2lim.inj m1).comm, hz1, hdz]
    obtain ⟨N, hm1N, hdzN⟩ := (hc2lim (n + 1 + 1)).2 m1 _ hdz1_lim
    let zN := ((sysTrans S2 m1 N hm1N).f (n + 1)).toFun z1
    have hdzN' : ((S2.obj N).d (n + 1)).toFun zN = ((S2.obj N).obj (n + 1 + 1)).zero := by
      dsimp only [zN]
      rw [(sysTrans S2 m1 N hm1N).comm, hdzN]
    obtain ⟨xN, wN, hdxN, hdwN⟩ := (hfQ N n).2 zN hdzN'
    refine ⟨((c1.inj N).f (n + 1)).toFun xN, (L2.obj n).add u1 (((c2.inj N).f n).toFun wN), ?_, ?_⟩
    · rw [(c1.inj N).comm, hdxN, ((c1.inj N).f (n + 1 + 1)).map_zero]
    · rw [(L2.d n).map_add, hdu1, (c2.inj N).comm, hdwN, abHom_map_sub,
          ← hQlim N (n + 1) zN, directCocone_trans c2lim hm1N, hz1,
          hSq1 N (n + 1) xN, ab_sub_add_sub]

/-! ### Section 4: Concrete Positive & Counterexample Witnesses -/

private def zeroAbHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_zero := rfl
  map_neg := fun _ => (ab_neg_zero B).symm

private def idAbHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

private def castAbHom {A B : AbGroup} (h : A = B) : AbHom A B :=
  h ▸ idAbHom A

private theorem castAbHom_comp {A B C : AbGroup} (h1 : A = B) (h2 : B = C) (x : A.Carrier) :
    (castAbHom h2).toFun ((castAbHom h1).toFun x) = (castAbHom (h1.trans h2)).toFun x := by
  subst h1; subst h2; rfl

private theorem castAbHom_symm {A B : AbGroup} (h : A = B) (y : B.Carrier) :
    (castAbHom h).toFun ((castAbHom h.symm).toFun y) = y := by
  subst h; rfl

private theorem castAbHom_symm_left {A B : AbGroup} (h : A = B) (x : A.Carrier) :
    (castAbHom h.symm).toFun ((castAbHom h).toFun x) = x := by
  subst h; rfl

private def evalFin1 (v : (finFreeAb 1).Carrier) : Int :=
  v ⟨0, Nat.zero_lt_one⟩

private def oneFin1 : (finFreeAb 1).Carrier :=
  fun _ => 1

/-- Degree-0 concentrated free complex Z[0] (bounded above with BP = 0). -/
private def deg0FreeComplex : CochainComplex where
  obj := fun i => if i = 0 then finFreeAb 1 else finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/-- Unbounded finite-rank free complex with Z in every degree i >= 0. -/
private def unboundedFreeComplex : CochainComplex where
  obj := fun i => if 0 ≤ i then finFreeAb 1 else finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/-- Truncated shifted complex at stage n: Z in degrees [s, s + n), zero elsewhere. -/
private def truncComplex (s : Int) (n : Nat) : CochainComplex where
  obj := fun j => if s ≤ j ∧ j < s + (n : Int) then finFreeAb 1 else finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/-- Limit shifted complex: Z in degrees j >= s, zero elsewhere. -/
private def shiftLimComplex (s : Int) : CochainComplex where
  obj := fun j => if s ≤ j then finFreeAb 1 else finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

private theorem truncObj_eq_one {s j : Int} {n : Nat} (h : s ≤ j ∧ j < s + (n : Int)) :
    (truncComplex s n).obj j = finFreeAb 1 := by
  dsimp only [truncComplex]
  rw [if_pos h]

private theorem truncObj_eq_zero {s j : Int} {n : Nat} (h : ¬ (s ≤ j ∧ j < s + (n : Int))) :
    (truncComplex s n).obj j = finFreeAb 0 := by
  dsimp only [truncComplex]
  rw [if_neg h]

private theorem shiftLimObj_eq_one {s j : Int} (h : s ≤ j) :
    (shiftLimComplex s).obj j = finFreeAb 1 := by
  dsimp only [shiftLimComplex]
  rw [if_pos h]

private theorem shiftLimObj_eq_zero {s j : Int} (h : ¬ (s ≤ j)) :
    (shiftLimComplex s).obj j = finFreeAb 0 := by
  dsimp only [shiftLimComplex]
  rw [if_neg h]

private def truncStep (s : Int) (n : Nat) : CochainMap (truncComplex s n) (truncComplex s (n + 1)) where
  f := fun j =>
    if h1 : s ≤ j ∧ j < s + (n : Int) then
      have h2 : s ≤ j ∧ j < s + ((n + 1 : Nat) : Int) := by omega
      castAbHom ((truncObj_eq_one h1).trans (truncObj_eq_one h2).symm)
    else
      zeroAbHom ((truncComplex s n).obj j) ((truncComplex s (n + 1)).obj j)
  comm := fun j _ => by
    dsimp only [truncComplex, zeroAbHom]
    by_cases h1 : s ≤ j + 1 ∧ j + 1 < s + (n : Int)
    · rw [dif_pos h1]
      exact ((castAbHom _).map_zero).symm
    · rw [dif_neg h1]

private def truncSys (s : Int) : DirectSystem where
  obj := truncComplex s
  step := truncStep s

private def truncInj (s : Int) (n : Nat) : CochainMap (truncComplex s n) (shiftLimComplex s) where
  f := fun j =>
    if h1 : s ≤ j ∧ j < s + (n : Int) then
      castAbHom ((truncObj_eq_one h1).trans (shiftLimObj_eq_one h1.1).symm)
    else
      zeroAbHom ((truncComplex s n).obj j) ((shiftLimComplex s).obj j)
  comm := fun j _ => by
    dsimp only [truncComplex, shiftLimComplex, zeroAbHom]
    by_cases h1 : s ≤ j + 1 ∧ j + 1 < s + (n : Int)
    · rw [dif_pos h1]
      exact ((castAbHom _).map_zero).symm
    · rw [dif_neg h1]

private def truncCocone (s : Int) : DirectCocone (truncSys s) (shiftLimComplex s) where
  inj := truncInj s
  comm := fun n k x => by
    dsimp only [truncSys, truncInj, truncStep]
    by_cases h1 : s ≤ k ∧ k < s + (n : Int)
    · have h2 : s ≤ k ∧ k < s + ((n + 1 : Nat) : Int) := by omega
      rw [dif_pos h1, dif_pos h2, dif_pos h1]
      exact castAbHom_comp _ _ x
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : s ≤ k ∧ k < s + ((n + 1 : Nat) : Int)
      · rw [dif_pos h2]
        exact (castAbHom _).map_zero
      · rw [dif_neg h2]
        rfl

private theorem finFree0_all_zero {A : AbGroup} (h : A = finFreeAb 0) (x : A.Carrier) :
    x = A.zero := by
  subst h
  funext r; exact Fin.elim0 r

private theorem truncCocone_isColimit (s : Int) : IsDirectColimit (truncCocone s) := by
  intro k
  constructor
  · intro y
    by_cases hs : s ≤ k
    · let n : Nat := (k - s).toNat + 1
      have h1 : s ≤ k ∧ k < s + (n : Int) := by omega
      let heq : (truncComplex s n).obj k = (shiftLimComplex s).obj k :=
        (truncObj_eq_one h1).trans (shiftLimObj_eq_one hs).symm
      refine ⟨n, (castAbHom heq.symm).toFun y, ?_⟩
      dsimp only [truncCocone, truncInj]
      rw [dif_pos h1]
      exact castAbHom_symm heq y
    · refine ⟨0, ((truncComplex s 0).obj k).zero, ?_⟩
      exact (finFree0_all_zero (shiftLimObj_eq_zero hs) _).trans
        (finFree0_all_zero (shiftLimObj_eq_zero hs) y).symm
  · intro n x hx0
    refine ⟨n, Nat.le_refl n, ?_⟩
    rw [sysTrans_refl]
    dsimp only [idCochainMap, truncSys]
    by_cases h1 : s ≤ k ∧ k < s + (n : Int)
    · dsimp only [truncSys, truncCocone, truncInj] at x hx0
      rw [dif_pos h1] at hx0
      let heq : (truncComplex s n).obj k = (shiftLimComplex s).obj k :=
        (truncObj_eq_one h1).trans (shiftLimObj_eq_one h1.1).symm
      have h2 := congrArg (castAbHom heq.symm).toFun hx0
      rw [castAbHom_comp, (castAbHom heq.symm).map_zero] at h2
      exact h2
    · exact finFree0_all_zero (truncObj_eq_zero h1) x

private theorem truncSys_bounded_below (s : Int) : IsUniformlyBoundedBelow (truncSys s) := by
  refine ⟨s, fun n j hj x => ?_⟩
  exact finFree0_all_zero (truncObj_eq_zero (by omega)) x

private theorem deg0FreeComplex_bounded_free : IsBoundedAboveFinFree deg0FreeComplex := by
  constructor
  · refine ⟨0, fun i hi x => ?_⟩
    have hne : i ≠ 0 := by omega
    have h0 : deg0FreeComplex.obj i = finFreeAb 0 := by
      dsimp only [deg0FreeComplex]; rw [if_neg hne]
    exact finFree0_all_zero h0 x
  · intro i
    dsimp only [deg0FreeComplex]
    by_cases h0 : i = 0
    · rw [if_pos h0]; exact ⟨1, rfl⟩
    · rw [if_neg h0]; exact ⟨0, rfl⟩

/-- Canonical isomorphism F^k -> Hom(Z[0], F)^k. -/
private def deg0HomIso (F : CochainComplex) (k : Int) :
    AbHom (F.obj k) (homObj deg0FreeComplex F k) :=
  let hP0 : deg0FreeComplex.obj 0 = finFreeAb 1 := by
    dsimp only [deg0FreeComplex]; rw [if_pos rfl]
  let hFk : F.obj k = F.obj (0 + k) := congrArg F.obj (Int.zero_add k).symm
  { toFun := fun z i =>
      if h0 : i = 0 then
        h0 ▸ {
          toFun := fun v =>
            intSmul (F.obj (0 + k)) (evalFin1 ((castAbHom hP0).toFun v))
              ((castAbHom hFk).toFun z)
          map_add := fun v w => by
            rw [(castAbHom hP0).map_add]
            exact intSmul_add_left (F.obj (0 + k)) _ _ _
          map_zero := by
            rw [(castAbHom hP0).map_zero]
            rfl
          map_neg := fun v => by
            rw [(castAbHom hP0).map_neg]
            exact intSmul_neg_left (F.obj (0 + k)) _ _ }
      else
        zeroAbHom (deg0FreeComplex.obj i) (F.obj (i + k))
    map_add := fun z1 z2 => funext fun i => by
      by_cases h0 : i = 0
      · subst h0
        apply abHom_ext
        intro v
        dsimp only [homObj]
        simp only [↓reduceDIte]
        rw [(castAbHom hFk).map_add]
        cases evalFin1 ((castAbHom hP0).toFun v) with
        | ofNat n => exact natSmul_add (F.obj (0 + k)) n _ _
        | negSucc n =>
          dsimp only [intSmul]
          rw [natSmul_add, ab_neg_add]
      · apply abHom_ext
        intro _
        dsimp only [homObj]
        simp only [h0, ↓reduceDIte]
        dsimp only [zeroAbHom]
        exact ((F.obj (i + k)).zero_add _).symm
    map_zero := funext fun i => by
      by_cases h0 : i = 0
      · subst h0
        apply abHom_ext
        intro v
        dsimp only [homObj]
        simp only [↓reduceDIte]
        rw [(castAbHom hFk).map_zero]
        exact intSmul_zero_right (F.obj (0 + k)) _
      · apply abHom_ext
        intro _
        dsimp only [homObj]
        simp only [h0, ↓reduceDIte]
        rfl
    map_neg := fun z => funext fun i => by
      by_cases h0 : i = 0
      · subst h0
        apply abHom_ext
        intro v
        dsimp only [homObj]
        simp only [↓reduceDIte]
        rw [(castAbHom hFk).map_neg]
        cases evalFin1 ((castAbHom hP0).toFun v) with
        | ofNat n => exact natSmul_neg (F.obj (0 + k)) n _
        | negSucc n =>
          dsimp only [intSmul]
          rw [natSmul_neg]
      · apply abHom_ext
        intro _
        dsimp only [homObj]
        simp only [h0, ↓reduceDIte]
        dsimp only [zeroAbHom]
        exact (ab_neg_zero (F.obj (i + k))).symm }

private theorem deg0HomIso_bijective (F : CochainComplex) (k : Int) :
    (∀ x y, (deg0HomIso F k).toFun x = (deg0HomIso F k).toFun y → x = y) ∧
    (∀ y, ∃ x, (deg0HomIso F k).toFun x = y) := by
  let hP0 : deg0FreeComplex.obj 0 = finFreeAb 1 := by
    dsimp only [deg0FreeComplex]; rw [if_pos rfl]
  let hFk : F.obj k = F.obj (0 + k) := congrArg F.obj (Int.zero_add k).symm
  let e0 : (deg0FreeComplex.obj 0).Carrier := (castAbHom hP0.symm).toFun oneFin1
  constructor
  · intro x y hxy
    have h0 := congrArg (fun f => (f 0).toFun e0) hxy
    dsimp only [deg0HomIso, e0] at h0
    simp only [↓reduceDIte] at h0
    rw [castAbHom_symm] at h0
    change (F.obj (0 + k)).add (F.obj (0 + k)).zero ((castAbHom hFk).toFun x) =
           (F.obj (0 + k)).add (F.obj (0 + k)).zero ((castAbHom hFk).toFun y) at h0
    rw [(F.obj (0 + k)).zero_add, (F.obj (0 + k)).zero_add] at h0
    have h1 := congrArg (castAbHom hFk.symm).toFun h0
    rw [castAbHom_symm_left, castAbHom_symm_left] at h1
    exact h1
  · intro y
    refine ⟨(castAbHom hFk.symm).toFun ((y 0).toFun e0), funext fun i => ?_⟩
    by_cases h0 : i = 0
    · subst h0
      apply abHom_ext
      intro v
      dsimp only [deg0HomIso]
      simp only [↓reduceDIte]
      rw [castAbHom_symm]
      have hv1 : (castAbHom hP0).toFun v =
          intSmul (finFreeAb 1) (evalFin1 ((castAbHom hP0).toFun v)) oneFin1 := by
        funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := j.isLt; omega)
        rw [hj]
        have hmul := intSmul_int_val 1 (evalFin1 ((castAbHom hP0).toFun v)) oneFin1 ⟨0, Nat.zero_lt_one⟩
        change evalFin1 ((castAbHom hP0).toFun v) =
          intSmul (finFreeAb 1) (evalFin1 ((castAbHom hP0).toFun v)) oneFin1 ⟨0, Nat.zero_lt_one⟩
        rw [hmul]
        change evalFin1 ((castAbHom hP0).toFun v) = evalFin1 ((castAbHom hP0).toFun v) * 1
        rw [Int.mul_one]
      have hv2 := congrArg (castAbHom hP0.symm).toFun hv1
      rw [castAbHom_symm_left, abHom_map_intSmul] at hv2
      have hmap := congrArg (y 0).toFun hv2
      rw [abHom_map_intSmul] at hmap
      exact hmap.symm
    · apply abHom_ext
      intro v
      dsimp only [deg0HomIso]
      rw [dif_neg h0]
      have hPi0 : deg0FreeComplex.obj i = finFreeAb 0 := by
        dsimp only [deg0FreeComplex]; rw [if_neg h0]
      rw [finFree0_all_zero hPi0 v, (y i).map_zero]
      rfl

private theorem deg0HomIso_nat {F G : CochainComplex} (psi : CochainMap F G) (k : Int)
    (x : (F.obj k).Carrier) :
    (deg0HomIso G k).toFun ((psi.f k).toFun x) =
    (homPostCompObj deg0FreeComplex psi k).toFun ((deg0HomIso F k).toFun x) := by
  have hcast : ∀ (m : Int) (hm : k = m),
      (castAbHom (congrArg G.obj hm)).toFun ((psi.f k).toFun x) =
      (psi.f m).toFun ((castAbHom (congrArg F.obj hm)).toFun x) := by
    intro m hm; subst hm; rfl
  funext i
  by_cases h0 : i = 0
  · subst h0
    apply abHom_ext
    intro v
    dsimp only [deg0HomIso, homPostCompObj]
    simp only [↓reduceDIte]
    rw [abHom_map_intSmul, hcast (0 + k) (Int.zero_add k).symm]
  · apply abHom_ext
    intro _
    dsimp only [deg0HomIso, homPostCompObj]
    rw [dif_neg h0, dif_neg h0]
    dsimp only [zeroAbHom]
    exact ((psi.f (i + k)).map_zero).symm

private theorem id_isQuasiIso (C : CochainComplex) : IsQuasiIso (idCochainMap C) := by
  intro n
  constructor
  · intro x _ ⟨u, hdu⟩
    exact ⟨u, hdu⟩
  · intro y hdy
    refine ⟨y, (C.obj n).zero, hdy, ?_⟩
    rw [(C.d n).map_zero]
    exact (ab_sub_self (C.obj (n + 1)) y).symm

private theorem witness_positive :
    ∃ (P : CochainComplex)
      (S1 S2 S3 : DirectSystem)
      (L1 L2 L2lim L3 : CochainComplex)
      (c1 : DirectCocone S1 L1)
      (c2 : DirectCocone S2 L2)
      (c2lim : DirectCocone S2 L2lim)
      (c3 : DirectCocone S3 L3)
      (f : DirectSystemMap S1 S2)
      (g : CochainMap L1 L2)
      (qlim : CochainMap L2lim L2)
      (Hsys : DirectSystem) (HL : CochainComplex)
      (cH : DirectCocone Hsys HL)
      (u : DirectSystemMap S2 Hsys)
      (v : CochainMap L2 HL)
      (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
      (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k)),
      IsBoundedAboveFinFree P ∧
      IsUniformlyBoundedBelow S3 ∧
      IsDirectColimit c1 ∧
      IsDirectColimit c2lim ∧
      IsDirectColimit c3 ∧
      (∀ (n : Nat) (k : Int),
        (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eH n k).toFun x = y)) ∧
      (∀ k : Int,
        (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eHL k).toFun x = y)) ∧
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
        (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x)) ∧
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eHL k).toFun (((cH.inj n).f k).toFun x) =
        (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x)) ∧
      (∀ (n : Nat) (k : Int) (x : ((S2.obj n).obj k).Carrier),
        (qlim.f k).toFun (((c2lim.inj n).f k).toFun x) = ((c2.inj n).f k).toFun x) ∧
      IsColimitMap c1 c2 f g ∧
      IsColimitMap c2 cH u v ∧
      (∀ n : Nat, IsQuasiIso (f.level n)) ∧
      (∀ n : Nat, IsQuasiIso (u.level n)) ∧
      IsQuasiIso v ∧
      (∃ (n : Nat) (k : Int) (y : ((S3.obj (n + 1)).obj k).Carrier),
        ∀ x : ((S3.obj n).obj k).Carrier, ((S3.step n).f k).toFun x ≠ y) ∧
      (∃ (k : Int) (x : (L1.obj k).Carrier), (g.f k).toFun x ≠ (L2.obj k).zero) ∧
      IsQuasiIso qlim ∧
      IsQuasiIso g := by
  let S : DirectSystem := truncSys 2
  let L : CochainComplex := shiftLimComplex 2
  let c : DirectCocone S L := truncCocone 2
  let idSys : DirectSystemMap S S := {
    level := fun n => idCochainMap (S.obj n)
    comm := fun _ _ _ => rfl
  }
  let idL : CochainMap L L := idCochainMap L
  let eH : ∀ (n : Nat) (k : Int), AbHom ((S.obj n).obj k) (homObj deg0FreeComplex (S.obj n) k) :=
    fun n k => deg0HomIso (S.obj n) k
  let eHL : ∀ k : Int, AbHom (L.obj k) (homObj deg0FreeComplex L k) :=
    fun k => deg0HomIso L k
  have hCol : IsDirectColimit c := truncCocone_isColimit 2
  have hBB : IsUniformlyBoundedBelow S := truncSys_bounded_below 2
  have hStep : ∀ (n : Nat) (k : Int) (x : ((S.obj n).obj k).Carrier),
      (eH (n + 1) k).toFun (((S.step n).f k).toFun x) =
      (homPostCompObj deg0FreeComplex (S.step n) k).toFun ((eH n k).toFun x) :=
    fun n k x => deg0HomIso_nat (S.step n) k x
  have hInj : ∀ (n : Nat) (k : Int) (x : ((S.obj n).obj k).Carrier),
      (eHL k).toFun (((c.inj n).f k).toFun x) =
      (homPostCompObj deg0FreeComplex (c.inj n) k).toFun ((eH n k).toFun x) :=
    fun n k x => deg0HomIso_nat (c.inj n) k x
  have hStrict : ∃ (n : Nat) (k : Int) (y : ((S.obj (n + 1)).obj k).Carrier),
      ∀ x : ((S.obj n).obj k).Carrier, ((S.step n).f k).toFun x ≠ y := by
    have h2 : (2 : Int) ≤ 2 ∧ (2 : Int) < 2 + ((1 : Nat) : Int) := by omega
    have h0 : ¬ ((2 : Int) ≤ 2 ∧ (2 : Int) < 2 + ((0 : Nat) : Int)) := by omega
    let hEq : (S.obj 1).obj 2 = finFreeAb 1 := truncObj_eq_one h2
    refine ⟨0, 2, (castAbHom hEq.symm).toFun oneFin1, fun x heq => ?_⟩
    have hzero : ((S.step 0).f 2).toFun x = ((S.obj 1).obj 2).zero := by
      dsimp only [S, truncSys, truncStep]
      rw [dif_neg h0]
      rfl
    rw [hzero] at heq
    have h1 := congrArg (fun z => evalFin1 ((castAbHom hEq).toFun z)) heq
    rw [(castAbHom hEq).map_zero, castAbHom_symm] at h1
    change (0 : Int) = 1 at h1
    omega
  have hNonZero : ∃ (k : Int) (x : (L.obj k).Carrier), (idL.f k).toFun x ≠ (L.obj k).zero := by
    have h2 : (2 : Int) ≤ 2 := by omega
    let hEq : L.obj 2 = finFreeAb 1 := shiftLimObj_eq_one h2
    refine ⟨2, (castAbHom hEq.symm).toFun oneFin1, fun heq => ?_⟩
    have h1 := congrArg (fun z => evalFin1 ((castAbHom hEq).toFun z)) heq
    dsimp only [idL, idCochainMap] at h1
    rw [castAbHom_symm, (castAbHom hEq).map_zero] at h1
    change (1 : Int) = 0 at h1
    omega
  exact ⟨deg0FreeComplex, S, S, S, L, L, L, L, c, c, c, c, idSys, idL, idL, S, L, c,
         idSys, idL, eH, eHL,
         deg0FreeComplex_bounded_free, hBB, hCol, hCol, hCol,
         fun n k => deg0HomIso_bijective (S.obj n) k,
         fun k => deg0HomIso_bijective L k,
         hStep, hInj,
         fun _ _ _ => rfl,
         fun _ _ _ => rfl,
         fun _ _ _ => rfl,
         fun n => id_isQuasiIso (S.obj n),
         fun n => id_isQuasiIso (S.obj n),
         id_isQuasiIso L,
         hStrict, hNonZero, id_isQuasiIso L, id_isQuasiIso L⟩

private theorem witness_counterexample :
    ∃ (P : CochainComplex) (S : DirectSystem) (L : CochainComplex) (c : DirectCocone S L),
      (∀ i : Int, ∃ r : Nat, P.obj i = finFreeAb r) ∧
      IsUniformlyBoundedBelow S ∧
      IsDirectColimit c ∧
      ¬ IsHomColimit P c := by
  let S : DirectSystem := truncSys 0
  let L : CochainComplex := shiftLimComplex 0
  let c : DirectCocone S L := truncCocone 0
  have hFree : ∀ i : Int, ∃ r : Nat, unboundedFreeComplex.obj i = finFreeAb r := by
    intro i
    dsimp only [unboundedFreeComplex]
    by_cases h0 : 0 ≤ i
    · rw [if_pos h0]; exact ⟨1, rfl⟩
    · rw [if_neg h0]; exact ⟨0, rfl⟩
  refine ⟨unboundedFreeComplex, S, L, c, hFree, truncSys_bounded_below 0, truncCocone_isColimit 0, ?_⟩
  intro hHom
  let y : (homObj unboundedFreeComplex L 0).Carrier := fun i =>
    if h0 : 0 ≤ i then
      have h0' : (0 : Int) ≤ i + 0 := by omega
      have hP1 : unboundedFreeComplex.obj i = finFreeAb 1 := by
        dsimp only [unboundedFreeComplex]; rw [if_pos h0]
      have hL1 : L.obj (i + 0) = finFreeAb 1 := shiftLimObj_eq_one h0'
      castAbHom (hP1.trans hL1.symm)
    else
      zeroAbHom (unboundedFreeComplex.obj i) (L.obj (i + 0))
  obtain ⟨n, x, hx⟩ := (hHom 0).1 y
  let i : Int := (n : Int)
  have hi0 : (0 : Int) ≤ i := by omega
  have hi0' : (0 : Int) ≤ i + 0 := by omega
  have hnotlt : ¬ ((0 : Int) ≤ i + 0 ∧ i + 0 < 0 + (n : Int)) := by omega
  have hP1 : unboundedFreeComplex.obj i = finFreeAb 1 := by
    dsimp only [unboundedFreeComplex]; rw [if_pos hi0]
  have hL1 : L.obj (i + 0) = finFreeAb 1 := shiftLimObj_eq_one hi0'
  have hEq := congrArg (fun f => (f i).toFun ((castAbHom hP1.symm).toFun oneFin1)) hx
  have hLHS : ((homPostCompObj unboundedFreeComplex (c.inj n) 0).toFun x i).toFun
      ((castAbHom hP1.symm).toFun oneFin1) = (L.obj (i + 0)).zero := by
    dsimp only [homPostCompObj, c, truncCocone, truncInj]
    rw [dif_neg hnotlt]
    rfl
  rw [hLHS] at hEq
  have hval := congrArg (fun z => evalFin1 ((castAbHom hL1).toFun z)) hEq
  rw [(castAbHom hL1).map_zero] at hval
  have hrhs : evalFin1 ((castAbHom hL1).toFun ((y i).toFun ((castAbHom hP1.symm).toFun oneFin1))) = 1 := by
    dsimp only [y]
    rw [dif_pos hi0, castAbHom_comp, castAbHom_comp]
    rfl
  rw [hrhs] at hval
  change (0 : Int) = 1 at hval
  omega

/-! ### Section 5: Main Theorem Assembly -/

private theorem main_proof :
    (∀ (P : CochainComplex) (S : DirectSystem) (L : CochainComplex) (c : DirectCocone S L),
      IsBoundedAboveFinFree P →
      IsUniformlyBoundedBelow S →
      IsDirectColimit c →
      IsHomColimit P c) ∧
    (∀ (P : CochainComplex)
       (S1 S2 S3 : DirectSystem)
       (L1 L2 L2lim L3 : CochainComplex)
       (c1 : DirectCocone S1 L1)
       (c2 : DirectCocone S2 L2)
       (c2lim : DirectCocone S2 L2lim)
       (c3 : DirectCocone S3 L3)
       (f : DirectSystemMap S1 S2)
       (g : CochainMap L1 L2)
       (qlim : CochainMap L2lim L2)
       (Hsys : DirectSystem) (HL : CochainComplex)
       (cH : DirectCocone Hsys HL)
       (u : DirectSystemMap S2 Hsys)
       (v : CochainMap L2 HL)
       (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
       (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k)),
      IsBoundedAboveFinFree P →
      IsUniformlyBoundedBelow S3 →
      IsDirectColimit c1 →
      IsDirectColimit c2lim →
      IsDirectColimit c3 →
      (∀ (n : Nat) (k : Int),
        (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eH n k).toFun x = y)) →
      (∀ k : Int,
        (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eHL k).toFun x = y)) →
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
        (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x)) →
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eHL k).toFun (((cH.inj n).f k).toFun x) =
        (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x)) →
      (∀ (n : Nat) (k : Int) (x : ((S2.obj n).obj k).Carrier),
        (qlim.f k).toFun (((c2lim.inj n).f k).toFun x) = ((c2.inj n).f k).toFun x) →
      IsColimitMap c1 c2 f g →
      IsColimitMap c2 cH u v →
      (∀ n : Nat, IsQuasiIso (f.level n)) →
      (∀ n : Nat, IsQuasiIso (u.level n)) →
      IsQuasiIso v →
      IsQuasiIso qlim ∧ IsQuasiIso g) ∧
    (∃ (P : CochainComplex)
       (S1 S2 S3 : DirectSystem)
       (L1 L2 L2lim L3 : CochainComplex)
       (c1 : DirectCocone S1 L1)
       (c2 : DirectCocone S2 L2)
       (c2lim : DirectCocone S2 L2lim)
       (c3 : DirectCocone S3 L3)
       (f : DirectSystemMap S1 S2)
       (g : CochainMap L1 L2)
       (qlim : CochainMap L2lim L2)
       (Hsys : DirectSystem) (HL : CochainComplex)
       (cH : DirectCocone Hsys HL)
       (u : DirectSystemMap S2 Hsys)
       (v : CochainMap L2 HL)
       (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
       (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k)),
      IsBoundedAboveFinFree P ∧
      IsUniformlyBoundedBelow S3 ∧
      IsDirectColimit c1 ∧
      IsDirectColimit c2lim ∧
      IsDirectColimit c3 ∧
      (∀ (n : Nat) (k : Int),
        (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eH n k).toFun x = y)) ∧
      (∀ k : Int,
        (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eHL k).toFun x = y)) ∧
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
        (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x)) ∧
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eHL k).toFun (((cH.inj n).f k).toFun x) =
        (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x)) ∧
      (∀ (n : Nat) (k : Int) (x : ((S2.obj n).obj k).Carrier),
        (qlim.f k).toFun (((c2lim.inj n).f k).toFun x) = ((c2.inj n).f k).toFun x) ∧
      IsColimitMap c1 c2 f g ∧
      IsColimitMap c2 cH u v ∧
      (∀ n : Nat, IsQuasiIso (f.level n)) ∧
      (∀ n : Nat, IsQuasiIso (u.level n)) ∧
      IsQuasiIso v ∧
      (∃ (n : Nat) (k : Int) (y : ((S3.obj (n + 1)).obj k).Carrier),
        ∀ x : ((S3.obj n).obj k).Carrier, ((S3.step n).f k).toFun x ≠ y) ∧
      (∃ (k : Int) (x : (L1.obj k).Carrier), (g.f k).toFun x ≠ (L2.obj k).zero) ∧
      IsQuasiIso qlim ∧
      IsQuasiIso g) ∧
    (∃ (P : CochainComplex) (S : DirectSystem) (L : CochainComplex) (c : DirectCocone S L),
      (∀ i : Int, ∃ r : Nat, P.obj i = finFreeAb r) ∧
      IsUniformlyBoundedBelow S ∧
      IsDirectColimit c ∧
      ¬ IsHomColimit P c) :=
  ⟨hom_commutes_with_colimit, local_duality_two_square, witness_positive, witness_counterexample⟩

end OMA.P_mo_141792

theorem OMA.solution : type_of% @OMA.S_mo_141792.main :=
  OMA.P_mo_141792.main_proof
