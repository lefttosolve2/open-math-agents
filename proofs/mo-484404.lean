import OMAStatements.S_mo_484404

namespace OMA.P_mo_484404

open OMA.S_mo_484404

/-! ### Part 1: Positive Deductions from `f_* O_X ≅ O_Y` -/

private theorem ring_mul_zero (R : CRing) (c : R.carrier) : R.mul c R.zero = R.zero := by
  have hEq : R.add (R.mul c R.zero) (R.mul c R.zero) = R.mul c R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have hAdd := congrArg (R.add (R.neg (R.mul c R.zero))) hEq
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hAdd
  exact hAdd

private theorem ring_zero_mul (R : CRing) (c : R.carrier) : R.mul R.zero c = R.zero := by
  rw [R.mul_comm]; exact ring_mul_zero R c

private theorem ring_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

private theorem ring_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

private theorem pushforward_inv_nat {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (hIso : PushforwardStructIso f) {U V : Y.OpenSet} (hUV : Y.le U V)
    (t : (X.O (f.preimage V)).carrier) :
    (Y.res hUV).toFun ((hIso.inv V).toFun t) =
      (hIso.inv U).toFun ((X.res (f.preimage_mono hUV)).toFun t) := by
  rw [← hIso.left_inv U ((Y.res hUV).toFun ((hIso.inv V).toFun t))]
  rw [← f.pullback_nat hUV ((hIso.inv V).toFun t), hIso.right_inv V t]

private theorem pushforward_triv_of_preimage_triv {X Y : RingedSpace}
    (f : RingedSpaceMor X Y) (hIso : PushforwardStructIso f)
    (V0 : Y.OpenSet) (r : Nat) (E : OModule X)
    (hE : Nonempty (LocalOModIso (f.preimage V0) E (freeOMod X r))) :
    Nonempty (LocalOModIso V0 (pushforwardMod f E) (freeOMod Y r)) := by
  rcases hE with ⟨e⟩
  refine ⟨{
    toHom := {
      app := fun U hU a i => (hIso.inv U).toFun (e.toHom.app (f.preimage U) (f.preimage_mono hU) a i)
      map_add := fun U hU a b => by
        funext i
        have hAdd := congrFun (e.toHom.map_add (f.preimage U) (f.preimage_mono hU) a b) i
        change (hIso.inv U).toFun (e.toHom.app (f.preimage U) (f.preimage_mono hU) (E.add (f.preimage U) a b) i) = _
        rw [hAdd]
        exact (hIso.inv U).map_add _ _
      map_smul := fun U hU c a => by
        funext i
        have hSmul := congrFun (e.toHom.map_smul (f.preimage U) (f.preimage_mono hU) ((f.pullback U).toFun c) a) i
        change (hIso.inv U).toFun (e.toHom.app (f.preimage U) (f.preimage_mono hU)
          (E.smul (f.preimage U) ((f.pullback U).toFun c) a) i) = _
        rw [hSmul]
        change (hIso.inv U).toFun ((X.O (f.preimage U)).mul ((f.pullback U).toFun c) _) = _
        rw [(hIso.inv U).map_mul, hIso.left_inv U c]
        rfl
      natural := fun {U V} hUV hV a => by
        funext i
        change (Y.res hUV).toFun ((hIso.inv V).toFun (e.toHom.app (f.preimage V) (f.preimage_mono hV) a i)) = _
        rw [pushforward_inv_nat f hIso hUV]
        have hNat := e.toHom.natural (f.preimage_mono hUV) (f.preimage_mono hV) a
        have hNatI := congrFun hNat i
        exact congrArg (hIso.inv U).toFun hNatI }
    invHom := {
      app := fun U hU b =>
        e.invHom.app (f.preimage U) (f.preimage_mono hU) (fun i => (f.pullback U).toFun (b i))
      map_add := fun U hU b1 b2 => by
        have hEq : (fun i => (f.pullback U).toFun ((Y.O U).add (b1 i) (b2 i))) =
            (freeOMod X r).add (f.preimage U) (fun i => (f.pullback U).toFun (b1 i))
              (fun i => (f.pullback U).toFun (b2 i)) := by
          funext i; exact (f.pullback U).map_add (b1 i) (b2 i)
        change e.invHom.app (f.preimage U) (f.preimage_mono hU)
            (fun i => (f.pullback U).toFun ((Y.O U).add (b1 i) (b2 i))) = _
        rw [hEq]
        exact e.invHom.map_add (f.preimage U) (f.preimage_mono hU) _ _
      map_smul := fun U hU c b => by
        have hEq : (fun i => (f.pullback U).toFun ((Y.O U).mul c (b i))) =
            (freeOMod X r).smul (f.preimage U) ((f.pullback U).toFun c)
              (fun i => (f.pullback U).toFun (b i)) := by
          funext i; exact (f.pullback U).map_mul c (b i)
        change e.invHom.app (f.preimage U) (f.preimage_mono hU)
            (fun i => (f.pullback U).toFun ((Y.O U).mul c (b i))) = _
        rw [hEq]
        exact e.invHom.map_smul (f.preimage U) (f.preimage_mono hU) _ _
      natural := fun {U V} hUV hV b => by
        have hNat := e.invHom.natural (f.preimage_mono hUV) (f.preimage_mono hV)
          (fun i => (f.pullback V).toFun (b i))
        change E.res (f.preimage_mono hUV) (e.invHom.app (f.preimage V) (f.preimage_mono hV)
            (fun i => (f.pullback V).toFun (b i))) = _
        rw [hNat]
        congr 1
        funext i
        exact f.pullback_nat hUV (b i) }
    left_inv := fun U hU a => by
      have hEq : (fun i => (f.pullback U).toFun ((hIso.inv U).toFun
          (e.toHom.app (f.preimage U) (f.preimage_mono hU) a i))) =
          e.toHom.app (f.preimage U) (f.preimage_mono hU) a := by
        funext i; exact hIso.right_inv U _
      change e.invHom.app (f.preimage U) (f.preimage_mono hU)
          (fun i => (f.pullback U).toFun ((hIso.inv U).toFun
            (e.toHom.app (f.preimage U) (f.preimage_mono hU) a i))) = a
      rw [hEq]
      exact e.left_inv (f.preimage U) (f.preimage_mono hU) a
    right_inv := fun U hU b => by
      funext i
      have hR := congrFun (e.right_inv (f.preimage U) (f.preimage_mono hU)
          (fun k => (f.pullback U).toFun (b k))) i
      change (hIso.inv U).toFun (e.toHom.app (f.preimage U) (f.preimage_mono hU)
          (e.invHom.app (f.preimage U) (f.preimage_mono hU)
            (fun k => (f.pullback U).toFun (b k))) i) = b i
      rw [hR]
      exact hIso.left_inv U (b i) }⟩

private theorem ringSumFin_zero (R : CRing) (n : Nat) (g : Fin n → R.carrier)
    (hg : ∀ i, g i = R.zero) : ringSumFin R n g = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (ringSumFin R n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (g ⟨n, Nat.lt_succ_self n⟩) = R.zero
    rw [ih _ (fun i => hg _), hg _, R.zero_add]

private theorem ringSumFin_single (R : CRing) (n : Nat) (g : Fin n → R.carrier)
    (k : Fin n) (hg : ∀ i : Fin n, i.val ≠ k.val → g i = R.zero) :
    ringSumFin R n g = g k := by
  induction n with
  | zero => exact absurd k.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    change R.add (ringSumFin R n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (g ⟨n, Nat.lt_succ_self n⟩) = g k
    by_cases hk : k.val = n
    · have hkEq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      rw [ringSumFin_zero R n _ (fun i => hg _ (by rw [hk]; exact Nat.ne_of_lt i.isLt)), R.zero_add, hkEq]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hk
      have hLast : g ⟨n, Nat.lt_succ_self n⟩ = R.zero := hg ⟨n, Nat.lt_succ_self n⟩ (fun h => hk h.symm)
      rw [hLast, ring_add_zero]
      exact ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hlt⟩
        (fun i hi => hg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)

private theorem freeHomToMatrix_matrixToFreeHom {X : RingedSpace} (U0 : X.OpenSet)
    (r s : Nat) (mat : Fin s → Fin r → (X.O U0).carrier) :
    ∀ j i, freeHomToMatrix (matrixToFreeHom U0 r s mat) j i = mat j i := by
  intro j i
  unfold freeHomToMatrix matrixToFreeHom
  dsimp only
  rw [ringSumFin_single (X.O U0) r _ i]
  · simp only [ite_true]
    rw [ring_mul_one, X.res_id]
  · intro k hk
    simp only [hk, ite_false]
    exact ring_mul_zero (X.O U0) _

private theorem freeMod_hom_zero {X : RingedSpace} {U0 : X.OpenSet} {r s : Nat}
    (φ : LocalOModHom U0 (freeOMod X r) (freeOMod X s))
    (U : X.OpenSet) (hU : X.le U U0) :
    φ.app U hU ((freeOMod X r).zero U) = (freeOMod X s).zero U := by
  have hEq : (freeOMod X r).smul U (X.O U).zero ((freeOMod X r).zero U) = (freeOMod X r).zero U := by
    funext i; exact ring_zero_mul (X.O U) _
  rw [← hEq, φ.map_smul]
  funext j
  exact ring_zero_mul (X.O U) _

private theorem matrixToFreeHom_freeHomToMatrix {X : RingedSpace} {U0 : X.OpenSet}
    {r s : Nat} (φ : LocalOModHom U0 (freeOMod X r) (freeOMod X s)) :
    LocalOModHomEq (matrixToFreeHom U0 r s (freeHomToMatrix φ)) φ := by
  intro U hU a
  -- Basis decomposition: for every `n ≤ r`, `φ` applied to the prefix of `a` of length `n`
  -- equals the prefix sum of `ringSumFin`.
  let prefixVec : (n : Nat) → (freeOMod X r).sec U :=
    fun n k => if k.val < n then a k else (X.O U).zero
  have hPref : ∀ (n : Nat) (hn : n ≤ r) (j : Fin s),
      ringSumFin (X.O U) n (fun i =>
        (X.O U).mul ((X.res hU).toFun (freeHomToMatrix φ j ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩))
          (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩)) =
      φ.app U hU (prefixVec n) j := by
    intro n
    induction n with
    | zero =>
      intro _ j
      have hZ : prefixVec 0 = (freeOMod X r).zero U := by
        funext k; simp [prefixVec, Nat.not_lt_zero, freeOMod]
      rw [hZ, freeMod_hom_zero φ U hU]
      rfl
    | succ n ih =>
      intro hn j
      have hn' : n ≤ r := Nat.le_of_succ_le hn
      let idx : Fin r := ⟨n, hn⟩
      let basis : (freeOMod X r).sec U :=
        fun k => if k.val = n then (X.O U).one else (X.O U).zero
      have hSplit : prefixVec (n + 1) =
          (freeOMod X r).add U (prefixVec n) ((freeOMod X r).smul U (a idx) basis) := by
        funext k
        change (if k.val < n + 1 then a k else (X.O U).zero) =
          (X.O U).add (if k.val < n then a k else (X.O U).zero)
            ((X.O U).mul (a idx) (if k.val = n then (X.O U).one else (X.O U).zero))
        by_cases hkn : k.val < n
        · have hne : k.val ≠ n := Nat.ne_of_lt hkn
          have hlt1 : k.val < n + 1 := Nat.lt_succ_of_lt hkn
          simp only [hkn, hne, hlt1, ite_true, ite_false]
          rw [ring_mul_zero, ring_add_zero]
        · by_cases heq : k.val = n
          · have hlt1 : k.val < n + 1 := by rw [heq]; exact Nat.lt_succ_self n
            have hkEq : k = idx := Fin.ext heq
            rw [if_pos hlt1, if_neg hkn, if_pos heq, ring_mul_one, (X.O U).zero_add, hkEq]
          · have hnot1 : ¬ (k.val < n + 1) := fun h =>
              heq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hkn))
            rw [if_neg hnot1, if_neg hkn, if_neg heq, ring_mul_zero, (X.O U).zero_add]
      have hApp : φ.app U hU (prefixVec (n + 1)) j =
          (X.O U).add (φ.app U hU (prefixVec n) j) ((X.O U).mul (a idx) (φ.app U hU basis j)) := by
        have h1 := congrFun (φ.map_add U hU (prefixVec n) ((freeOMod X r).smul U (a idx) basis)) j
        have h2 := congrFun (φ.map_smul U hU (a idx) basis) j
        rw [hSplit, h1]
        change (X.O U).add (φ.app U hU (prefixVec n) j) (φ.app U hU ((freeOMod X r).smul U (a idx) basis) j) = _
        rw [h2]
        rfl
      rw [hApp]
      change (X.O U).add
          (ringSumFin (X.O U) n (fun i =>
            (X.O U).mul ((X.res hU).toFun (freeHomToMatrix φ j ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn'⟩))
              (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn'⟩)))
          ((X.O U).mul ((X.res hU).toFun (freeHomToMatrix φ j idx)) (a idx)) =
        (X.O U).add (φ.app U hU (prefixVec n) j) ((X.O U).mul (a idx) (φ.app U hU basis j))
      rw [ih hn' j]
      congr 1
      rw [(X.O U).mul_comm]
      congr 1
      -- Show `(X.res hU) (freeHomToMatrix φ j idx) = φ.app U hU basis j` by naturality of `φ`
      have hBasisRes : (freeOMod X r).res hU
          (fun k => if k.val = idx.val then (X.O U0).one else (X.O U0).zero) = basis := by
        funext k
        change (X.res hU).toFun (if k.val = n then (X.O U0).one else (X.O U0).zero) =
          if k.val = n then (X.O U).one else (X.O U).zero
        by_cases hkn : k.val = n
        · simp only [hkn, ite_true]; exact (X.res hU).map_one
        · simp only [hkn, ite_false]; exact (X.res hU).map_zero
      have hNat := congrFun (φ.natural hU (X.le_refl U0)
        (fun k => if k.val = idx.val then (X.O U0).one else (X.O U0).zero)) j
      rw [hBasisRes] at hNat
      exact hNat
  funext j
  have hFull : prefixVec r = a := by
    funext k; simp [prefixVec, k.isLt]
  have hFinal := hPref r (Nat.le_refl r) j
  rw [hFull] at hFinal
  exact hFinal

private theorem pullbackFreeHom_inj {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (hIso : PushforwardStructIso f) (V0 : Y.OpenSet) (r s : Nat)
    (φ ψ : LocalOModHom V0 (freeOMod Y r) (freeOMod Y s))
    (hEq : LocalOModHomEq (pullbackFreeHom f V0 r s φ) (pullbackFreeHom f V0 r s ψ)) :
    LocalOModHomEq φ ψ := by
  have hMat : freeHomToMatrix φ = freeHomToMatrix ψ := by
    funext j i
    have h1 := congrFun (hEq (f.preimage V0) (X.le_refl (f.preimage V0))
      (fun k => if k.val = i.val then (X.O (f.preimage V0)).one else (X.O (f.preimage V0)).zero)) j
    change freeHomToMatrix (pullbackFreeHom f V0 r s φ) j i =
      freeHomToMatrix (pullbackFreeHom f V0 r s ψ) j i at h1
    unfold pullbackFreeHom at h1
    rw [freeHomToMatrix_matrixToFreeHom, freeHomToMatrix_matrixToFreeHom] at h1
    have h2 := congrArg (hIso.inv V0).toFun h1
    rw [hIso.left_inv V0, hIso.left_inv V0] at h2
    exact h2
  intro U hU a
  rw [← matrixToFreeHom_freeHomToMatrix φ U hU a, ← matrixToFreeHom_freeHomToMatrix ψ U hU a, hMat]

private theorem pullbackFreeHom_surj {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (hIso : PushforwardStructIso f) (V0 : Y.OpenSet) (r s : Nat)
    (ψ : LocalOModHom (f.preimage V0) (freeOMod X r) (freeOMod X s)) :
    ∃ φ : LocalOModHom V0 (freeOMod Y r) (freeOMod Y s),
      LocalOModHomEq (pullbackFreeHom f V0 r s φ) ψ := by
  let matY : Fin s → Fin r → (Y.O V0).carrier :=
    fun j i => (hIso.inv V0).toFun (freeHomToMatrix ψ j i)
  refine ⟨matrixToFreeHom V0 r s matY, ?_⟩
  intro U hU a
  have hMat : (fun j i => (f.pullback V0).toFun (freeHomToMatrix (matrixToFreeHom V0 r s matY) j i)) =
      freeHomToMatrix ψ := by
    funext j i
    rw [freeHomToMatrix_matrixToFreeHom]
    exact hIso.right_inv V0 (freeHomToMatrix ψ j i)
  unfold pullbackFreeHom
  rw [hMat]
  exact matrixToFreeHom_freeHomToMatrix ψ U hU a

/-! ### Part 2: `xorSumNat`, `xorSumInt`, and Ring Laws for `Laurent3` -/

private theorem xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
private theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xor_self' (a : Bool) : xor a a = false := by cases a <;> rfl
private theorem xor_false' (a : Bool) : xor a false = a := by cases a <;> rfl
private theorem false_xor' (a : Bool) : xor false a = a := by cases a <;> rfl
private theorem and_xor_left (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem and_xor_right (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorSumNat_congr (N : Nat) (f g : Nat → Bool)
    (h : ∀ r, r < N → f r = g r) : xorSumNat N f = xorSumNat N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change xor (xorSumNat n f) (f n) = xor (xorSumNat n g) (g n)
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]

private theorem xorSumNat_zero (N : Nat) (f : Nat → Bool)
    (h : ∀ r, r < N → f r = false) : xorSumNat N f = false := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change xor (xorSumNat n f) (f n) = false
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]
    rfl

private theorem xorSumNat_add (N : Nat) (f g : Nat → Bool) :
    xorSumNat N (fun r => xor (f r) (g r)) = xor (xorSumNat N f) (xorSumNat N g) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change xor (xorSumNat n (fun r => xor (f r) (g r))) (xor (f n) (g n)) =
      xor (xor (xorSumNat n f) (f n)) (xor (xorSumNat n g) (g n))
    rw [ih]
    let a := xorSumNat n f; let b := xorSumNat n g; let c := f n; let d := g n
    show xor (xor a b) (xor c d) = xor (xor a c) (xor b d)
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xorSumNat_comm (M N : Nat) (f : Nat → Nat → Bool) :
    xorSumNat M (fun i => xorSumNat N (fun j => f i j)) =
      xorSumNat N (fun j => xorSumNat M (fun i => f i j)) := by
  induction M with
  | zero =>
    change false = xorSumNat N (fun _ => false)
    exact (xorSumNat_zero N (fun _ => false) (fun _ _ => rfl)).symm
  | succ m ih =>
    change xor (xorSumNat m (fun i => xorSumNat N (fun j => f i j))) (xorSumNat N (fun j => f m j)) =
      xorSumNat N (fun j => xor (xorSumNat m (fun i => f i j)) (f m j))
    rw [ih, ← xorSumNat_add]

private theorem xorSumNat_and_left (N : Nat) (c : Bool) (f : Nat → Bool) :
    xorSumNat N (fun r => c && f r) = (c && xorSumNat N f) := by
  induction N with
  | zero => cases c <;> rfl
  | succ n ih =>
    change xor (xorSumNat n (fun r => c && f r)) (c && f n) = (c && xor (xorSumNat n f) (f n))
    rw [ih, and_xor_left]

private theorem xorSumNat_and_right (N : Nat) (f : Nat → Bool) (c : Bool) :
    xorSumNat N (fun r => f r && c) = (xorSumNat N f && c) := by
  induction N with
  | zero => cases c <;> rfl
  | succ n ih =>
    change xor (xorSumNat n (fun r => f r && c)) (f n && c) = (xor (xorSumNat n f) (f n) && c)
    rw [ih, and_xor_right]

private theorem xorSumNat_single (N k : Nat) (hk : k < N) (f : Nat → Bool)
    (h : ∀ r, r < N → r ≠ k → f r = false) : xorSumNat N f = f k := by
  induction N with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    change xor (xorSumNat n f) (f n) = f k
    by_cases hkn : k = n
    · subst hkn
      rw [xorSumNat_zero k f (fun r hr => h r (Nat.lt_succ_of_lt hr) (Nat.ne_of_lt hr)), false_xor']
    · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [h n (Nat.lt_succ_self n) (fun e => hkn e.symm), xor_false']
      exact ih hlt (fun r hr hne => h r (Nat.lt_succ_of_lt hr) hne)

private theorem int_index_of_le (B : Nat) (a : Int) (ha : a.natAbs ≤ B) :
    ∃ r : Nat, r < 2 * B + 1 ∧ Int.ofNat r - Int.ofNat B = a := by
  cases a with
  | ofNat n =>
    have hn : n ≤ B := ha
    refine ⟨n + B, ?_, ?_⟩
    · rw [Nat.two_mul]
      exact Nat.lt_succ_of_le (Nat.add_le_add_right hn B)
    · have hEq : Int.ofNat (n + B) = Int.ofNat n + Int.ofNat B := rfl
      rw [hEq, Int.add_sub_cancel]
  | negSucc n =>
    have hn : n + 1 ≤ B := ha
    refine ⟨B - (n + 1), ?_, ?_⟩
    · have h1 : B - (n + 1) ≤ B := Nat.sub_le B (n + 1)
      have h2 : B < 2 * B + 1 := by
        rw [Nat.two_mul]
        exact Nat.lt_succ_of_le (Nat.le_add_right B B)
      exact Nat.lt_of_le_of_lt h1 h2
    · have hSub := Int.ofNat_sub (Nat.sub_le B (n + 1))
      have hSub2 : B - (B - (n + 1)) = n + 1 := Nat.sub_sub_self hn
      rw [hSub2] at hSub
      have hNeg : Int.ofNat (B - (n + 1)) - Int.ofNat B = -Int.ofNat (n + 1) := by
        rw [← Int.neg_sub]
        exact congrArg Neg.neg hSub.symm
      rw [hNeg]
      rfl

private theorem int_sub_natAbs_le (B r : Nat) (hr : r < 2 * B + 1) :
    (Int.ofNat r - Int.ofNat B).natAbs ≤ B := by
  by_cases hle : B ≤ r
  · have heq : Int.ofNat r - Int.ofNat B = Int.ofNat (r - B) := (Int.ofNat_sub hle).symm
    rw [heq]
    have hr' : r ≤ 2 * B := Nat.le_of_lt_succ hr
    exact Nat.sub_le_of_le_add (by rw [Nat.two_mul] at hr'; exact hr')
  · have hlt : r ≤ B := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    have heq : Int.ofNat r - Int.ofNat B = -(Int.ofNat (B - r)) := by
      rw [← Int.neg_sub]
      exact congrArg Neg.neg (Int.ofNat_sub hlt).symm
    rw [heq, Int.natAbs_neg]
    exact Nat.sub_le B r

private theorem xorSumInt_congr (B : Nat) (f g : Int → Bool)
    (h : ∀ t : Int, t.natAbs ≤ B → f t = g t) : xorSumInt B f = xorSumInt B g :=
  xorSumNat_congr (2 * B + 1) _ _ (fun r hr => h _ (int_sub_natAbs_le B r hr))

private theorem xorSumInt_zero (B : Nat) (f : Int → Bool)
    (h : ∀ t : Int, t.natAbs ≤ B → f t = false) : xorSumInt B f = false :=
  xorSumNat_zero (2 * B + 1) _ (fun r hr => h _ (int_sub_natAbs_le B r hr))

private theorem xorSumInt_add (B : Nat) (f g : Int → Bool) :
    xorSumInt B (fun t => xor (f t) (g t)) = xor (xorSumInt B f) (xorSumInt B g) :=
  xorSumNat_add (2 * B + 1) _ _

private theorem xorSumInt_comm (B1 B2 : Nat) (f : Int → Int → Bool) :
    xorSumInt B1 (fun i => xorSumInt B2 (fun j => f i j)) =
      xorSumInt B2 (fun j => xorSumInt B1 (fun i => f i j)) :=
  xorSumNat_comm (2 * B1 + 1) (2 * B2 + 1) _

private theorem xorSumInt_and_left (B : Nat) (c : Bool) (f : Int → Bool) :
    xorSumInt B (fun t => c && f t) = (c && xorSumInt B f) :=
  xorSumNat_and_left (2 * B + 1) c _

private theorem xorSumInt_and_right (B : Nat) (f : Int → Bool) (c : Bool) :
    xorSumInt B (fun t => f t && c) = (xorSumInt B f && c) :=
  xorSumNat_and_right (2 * B + 1) _ c

private theorem xorSumInt_single (B : Nat) (a : Int) (ha : a.natAbs ≤ B) (f : Int → Bool)
    (h : ∀ t : Int, t ≠ a → f t = false) : xorSumInt B f = f a := by
  rcases int_index_of_le B a ha with ⟨r0, hr0, hEq0⟩
  unfold xorSumInt
  rw [xorSumNat_single (2 * B + 1) r0 hr0]
  · rw [hEq0]
  · intro r _ hne
    apply h
    intro hEq
    have h1 : Int.ofNat r - Int.ofNat B = Int.ofNat r0 - Int.ofNat B := hEq.trans hEq0.symm
    have h2 : Int.ofNat r = Int.ofNat r0 := by
      have := congrArg (· + Int.ofNat B) h1
      rw [Int.sub_add_cancel, Int.sub_add_cancel] at this
      exact this
    exact hne (Int.ofNat.inj h2)

/-- Bound independence of `xorSumInt`: expanding the bound beyond the support leaves the sum unchanged. -/
private theorem xorSumInt_bound_indep (B0 B : Nat) (hB : B0 ≤ B) (f : Int → Bool)
    (hf : ∀ t : Int, B0 < t.natAbs → f t = false) :
    xorSumInt B f = xorSumInt B0 f := by
  induction B0 generalizing B f with
  | zero =>
    have h0 : ∀ t : Int, t ≠ 0 → f t = false := by
      intro t ht
      apply hf t
      cases t with
      | ofNat n =>
        cases n with
        | zero => exact absurd rfl ht
        | succ m => exact Nat.zero_lt_succ m
      | negSucc n => exact Nat.zero_lt_succ n
    rw [xorSumInt_single B 0 (Nat.zero_le B) f h0, xorSumInt_single 0 0 (Nat.le_refl 0) f h0]
  | succ b ih =>
    let fIn : Int → Bool := fun t => if t.natAbs ≤ b then f t else false
    let fPos : Int → Bool := fun t => if t = Int.ofNat (b + 1) then f t else false
    let fNeg : Int → Bool := fun t => if t = -(Int.ofNat (b + 1)) then f t else false
    have hDecomp : ∀ t : Int, f t = xor (fIn t) (xor (fPos t) (fNeg t)) := by
      intro t
      by_cases h1 : t.natAbs ≤ b
      · have hneP : t ≠ Int.ofNat (b + 1) := by
          intro he; subst he; exact Nat.not_lt_of_ge h1 (Nat.lt_succ_self b)
        have hneN : t ≠ -(Int.ofNat (b + 1)) := by
          intro he; subst he
          rw [Int.natAbs_neg] at h1
          exact Nat.not_lt_of_ge h1 (Nat.lt_succ_self b)
        dsimp only [fIn, fPos, fNeg]
        rw [if_pos h1, if_neg hneP, if_neg hneN, xor_false', xor_false']
      · by_cases h2 : t.natAbs = b + 1
        · cases t with
          | ofNat n =>
            have hn : n = b + 1 := h2
            subst hn
            have hneN : (Int.ofNat (b + 1) : Int) ≠ -(Int.ofNat (b + 1)) := fun h => Int.noConfusion h
            dsimp only [fIn, fPos, fNeg]
            rw [if_neg h1, if_pos rfl, if_neg hneN, xor_false', false_xor']
          | negSucc n =>
            have hn : n + 1 = b + 1 := h2
            have hn' : n = b := Nat.succ.inj hn
            subst hn'
            have hEqN : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
            have hneP : Int.negSucc n ≠ Int.ofNat (n + 1) := fun h => Int.noConfusion h
            dsimp only [fIn, fPos, fNeg]
            rw [if_neg h1, if_neg hneP, if_pos hEqN, false_xor', false_xor']
        · have hgt : b + 1 < t.natAbs :=
            Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.lt_of_not_ge h1)) (fun h => h2 h.symm)
          have hneP : t ≠ Int.ofNat (b + 1) := by
            intro he; subst he; exact h2 rfl
          have hneN : t ≠ -(Int.ofNat (b + 1)) := by
            intro he; subst he; exact h2 (Int.natAbs_neg _)
          dsimp only [fIn, fPos, fNeg]
          rw [hf t hgt, if_neg h1, if_neg hneP, if_neg hneN]
          rfl
    have hEqF : f = fun t => xor (fIn t) (xor (fPos t) (fNeg t)) := funext hDecomp
    rw [hEqF, xorSumInt_add, xorSumInt_add, xorSumInt_add, xorSumInt_add]
    have hIn : xorSumInt B fIn = xorSumInt (b + 1) fIn := by
      have hSupp : ∀ t : Int, b < t.natAbs → fIn t = false := by
        intro t ht
        have hnot : ¬ (t.natAbs ≤ b) := Nat.not_le_of_gt ht
        dsimp only [fIn]; rw [if_neg hnot]
      rw [ih B (Nat.le_of_succ_le hB) fIn hSupp, ih (b + 1) (Nat.le_succ b) fIn hSupp]
    have hPos : xorSumInt B fPos = xorSumInt (b + 1) fPos := by
      have hSupp : ∀ t : Int, t ≠ Int.ofNat (b + 1) → fPos t = false := by
        intro t ht; dsimp only [fPos]; rw [if_neg ht]
      rw [xorSumInt_single B (Int.ofNat (b + 1)) hB fPos hSupp,
          xorSumInt_single (b + 1) (Int.ofNat (b + 1)) (Nat.le_refl _) fPos hSupp]
    have hNeg : xorSumInt B fNeg = xorSumInt (b + 1) fNeg := by
      have hSupp : ∀ t : Int, t ≠ -(Int.ofNat (b + 1)) → fNeg t = false := by
        intro t ht; dsimp only [fNeg]; rw [if_neg ht]
      have hAbs : (-(Int.ofNat (b + 1))).natAbs = b + 1 := Int.natAbs_neg _
      rw [xorSumInt_single B (-(Int.ofNat (b + 1))) (by rw [hAbs]; exact hB) fNeg hSupp,
          xorSumInt_single (b + 1) (-(Int.ofNat (b + 1))) (by rw [hAbs]; exact Nat.le_refl _) fNeg hSupp]
    rw [hIn, hPos, hNeg]

/-- Affine reflection invariance of `xorSumInt`: `∑_{t ∈ [-B, B]} f(a - t) = ∑_{t ∈ [-B0, B0]} f(t)`
whenever `f` is supported in `[-B0, B0]` and `a.natAbs + B0 ≤ B`. -/
private theorem xorSumInt_shift_neg (B0 B : Nat) (a : Int) (hB : a.natAbs + B0 ≤ B)
    (f : Int → Bool) (hf : ∀ t : Int, B0 < t.natAbs → f t = false) :
    xorSumInt B (fun t => f (a - t)) = xorSumInt B0 f := by
  induction B0 generalizing f with
  | zero =>
    have h0 : ∀ t : Int, t ≠ 0 → f t = false := by
      intro t ht
      apply hf t
      cases t with
      | ofNat n =>
        cases n with
        | zero => exact absurd rfl ht
        | succ m => exact Nat.zero_lt_succ m
      | negSucc n => exact Nat.zero_lt_succ n
    have h0' : ∀ t : Int, t ≠ a → f (a - t) = false := by
      intro t ht
      apply h0
      intro hsub
      apply ht
      have h1 := congrArg (· + t) hsub
      rw [Int.sub_add_cancel, Int.zero_add] at h1
      exact h1.symm
    have haB : a.natAbs ≤ B := by rw [Nat.add_zero] at hB; exact hB
    rw [xorSumInt_single B a haB (fun t => f (a - t)) h0',
        xorSumInt_single 0 0 (Nat.le_refl 0) f h0, Int.sub_self]
  | succ b ih =>
    let fIn : Int → Bool := fun t => if t.natAbs ≤ b then f t else false
    let fPos : Int → Bool := fun t => if t = Int.ofNat (b + 1) then f t else false
    let fNeg : Int → Bool := fun t => if t = -(Int.ofNat (b + 1)) then f t else false
    have hDecomp : ∀ t : Int, f t = xor (fIn t) (xor (fPos t) (fNeg t)) := by
      intro t
      by_cases h1 : t.natAbs ≤ b
      · have hneP : t ≠ Int.ofNat (b + 1) := by
          intro he; subst he; exact Nat.not_lt_of_ge h1 (Nat.lt_succ_self b)
        have hneN : t ≠ -(Int.ofNat (b + 1)) := by
          intro he; subst he; rw [Int.natAbs_neg] at h1; exact Nat.not_lt_of_ge h1 (Nat.lt_succ_self b)
        dsimp only [fIn, fPos, fNeg]
        rw [if_pos h1, if_neg hneP, if_neg hneN, xor_false', xor_false']
      · by_cases h2 : t.natAbs = b + 1
        · cases t with
          | ofNat n =>
            have hn : n = b + 1 := h2; subst hn
            have hneN : (Int.ofNat (b + 1) : Int) ≠ -(Int.ofNat (b + 1)) := fun h => Int.noConfusion h
            dsimp only [fIn, fPos, fNeg]
            rw [if_neg h1, if_pos rfl, if_neg hneN, xor_false', false_xor']
          | negSucc n =>
            have hn : n = b := Nat.succ.inj h2; subst hn
            have hEqN : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
            have hneP : Int.negSucc n ≠ Int.ofNat (n + 1) := fun h => Int.noConfusion h
            dsimp only [fIn, fPos, fNeg]
            rw [if_neg h1, if_neg hneP, if_pos hEqN, false_xor', false_xor']
        · have hgt : b + 1 < t.natAbs :=
            Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.lt_of_not_ge h1)) (fun h => h2 h.symm)
          have hneP : t ≠ Int.ofNat (b + 1) := by intro he; subst he; exact h2 rfl
          have hneN : t ≠ -(Int.ofNat (b + 1)) := by intro he; subst he; exact h2 (Int.natAbs_neg _)
          dsimp only [fIn, fPos, fNeg]
          rw [hf t hgt, if_neg h1, if_neg hneP, if_neg hneN]
          rfl
    have hEqF : f = fun t => xor (fIn t) (xor (fPos t) (fNeg t)) := funext hDecomp
    rw [hEqF, xorSumInt_add, xorSumInt_add, xorSumInt_add, xorSumInt_add]
    have hIn : xorSumInt B (fun t => fIn (a - t)) = xorSumInt (b + 1) fIn := by
      have hSupp : ∀ t : Int, b < t.natAbs → fIn t = false := by
        intro t ht; dsimp only [fIn]; rw [if_neg (Nat.not_le_of_gt ht)]
      have hB' : a.natAbs + b ≤ B := Nat.le_trans (Nat.add_le_add_left (Nat.le_succ b) _) hB
      rw [ih hB' fIn hSupp, xorSumInt_bound_indep b (b + 1) (Nat.le_succ b) fIn hSupp]
    have hPos : xorSumInt B (fun t => fPos (a - t)) = xorSumInt (b + 1) fPos := by
      have hSupp1 : ∀ t : Int, t ≠ a - Int.ofNat (b + 1) → fPos (a - t) = false := by
        intro t ht
        have hne : a - t ≠ Int.ofNat (b + 1) := by
          intro hEq; apply ht
          have h1 := congrArg (fun z => a - z) hEq
          rw [Int.sub_sub_self] at h1
          exact h1
        dsimp only [fPos]; rw [if_neg hne]
      have hSupp2 : ∀ t : Int, t ≠ Int.ofNat (b + 1) → fPos t = false := by
        intro t ht; dsimp only [fPos]; rw [if_neg ht]
      have hAbs : (a - Int.ofNat (b + 1)).natAbs ≤ B := by
        have h1 : (a - Int.ofNat (b + 1)).natAbs ≤ a.natAbs + (b + 1) := by
          have hsub : a - Int.ofNat (b + 1) = a + -(Int.ofNat (b + 1)) := rfl
          rw [hsub]
          have hle := Int.natAbs_add_le a (-(Int.ofNat (b + 1)))
          rw [Int.natAbs_neg] at hle
          exact hle
        exact Nat.le_trans h1 hB
      rw [xorSumInt_single B (a - Int.ofNat (b + 1)) hAbs (fun t => fPos (a - t)) hSupp1,
          xorSumInt_single (b + 1) (Int.ofNat (b + 1)) (Nat.le_refl _) fPos hSupp2,
          Int.sub_sub_self]
    have hNeg : xorSumInt B (fun t => fNeg (a - t)) = xorSumInt (b + 1) fNeg := by
      have hSupp1 : ∀ t : Int, t ≠ a + Int.ofNat (b + 1) → fNeg (a - t) = false := by
        intro t ht
        have hne : a - t ≠ -(Int.ofNat (b + 1)) := by
          intro hEq; apply ht
          have h1 := congrArg (fun z => a - z) hEq
          rw [Int.sub_sub_self, Int.sub_neg] at h1
          exact h1
        dsimp only [fNeg]; rw [if_neg hne]
      have hSupp2 : ∀ t : Int, t ≠ -(Int.ofNat (b + 1)) → fNeg t = false := by
        intro t ht; dsimp only [fNeg]; rw [if_neg ht]
      have hAbs : (a + Int.ofNat (b + 1)).natAbs ≤ B :=
        Nat.le_trans (Int.natAbs_add_le a (Int.ofNat (b + 1))) hB
      have hAbs2 : (-(Int.ofNat (b + 1))).natAbs = b + 1 := Int.natAbs_neg _
      rw [xorSumInt_single B (a + Int.ofNat (b + 1)) hAbs (fun t => fNeg (a - t)) hSupp1,
          xorSumInt_single (b + 1) (-(Int.ofNat (b + 1))) (by rw [hAbs2]; exact Nat.le_refl _) fNeg hSupp2]
      have hEq : a - (a + Int.ofNat (b + 1)) = -(Int.ofNat (b + 1)) := by
        rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      rw [hEq]
    rw [hIn, hPos, hNeg]

/-- Translation invariance of `xorSumInt`: `∑_{t ∈ [-B, B]} f(t - a) = ∑_{t ∈ [-B0, B0]} f(t)`. -/
private theorem xorSumInt_shift_pos (B0 B : Nat) (a : Int) (hB : a.natAbs + B0 ≤ B)
    (f : Int → Bool) (hf : ∀ t : Int, B0 < t.natAbs → f t = false) :
    xorSumInt B (fun t => f (t - a)) = xorSumInt B0 f := by
  have hRef : ∀ t : Int, f (t - a) = (fun s => f (-s)) (a - t) := by
    intro t
    dsimp only
    rw [Int.neg_sub]
  have hfNeg : ∀ s : Int, B0 < s.natAbs → f (-s) = false := by
    intro s hs
    apply hf (-s)
    rw [Int.natAbs_neg]
    exact hs
  have hEqFun : (fun t => f (t - a)) = fun t => (fun s => f (-s)) (a - t) := funext hRef
  rw [hEqFun, xorSumInt_shift_neg B0 B a hB (fun s => f (-s)) hfNeg]
  have hEq0 : xorSumInt B0 (fun s => f (-s)) = xorSumInt B0 (fun s => f (0 - s)) := by
    congr 1; funext s; rw [Int.zero_sub]
  rw [hEq0, xorSumInt_shift_neg B0 B0 0 (by rw [Int.natAbs_zero, Nat.zero_add]; exact Nat.le_refl B0) f hf]

/-- Monomial multiplication on the left: `(x^a y^b z^c * f)(i, j, k) = f(i - a, j - b, k - c)`. -/
private theorem l3Mul_mono_left (a b c : Int) (f : Laurent3) (i j k : Int) :
    (l3Mul (l3Mono a b c) f).coeff i j k = f.coeff (i - a) (j - b) (k - c) := by
  change xorSumInt (a.natAbs + b.natAbs + c.natAbs) (fun a' =>
    xorSumInt (a.natAbs + b.natAbs + c.natAbs) (fun b' =>
      xorSumInt (a.natAbs + b.natAbs + c.natAbs) (fun c' =>
        decide (a' = a ∧ b' = b ∧ c' = c) && f.coeff (i - a') (j - b') (k - c')))) = _
  have ha : a.natAbs ≤ a.natAbs + b.natAbs + c.natAbs :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hb : b.natAbs ≤ a.natAbs + b.natAbs + c.natAbs :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hc : c.natAbs ≤ a.natAbs + b.natAbs + c.natAbs := Nat.le_add_left _ _
  rw [xorSumInt_single _ a ha]
  · rw [xorSumInt_single _ b hb]
    · rw [xorSumInt_single _ c hc]
      · simp
      · intro c' hne; simp [hne]
    · intro b' hne
      apply xorSumInt_zero; intro c' _; simp [hne]
  · intro a' hne
    apply xorSumInt_zero; intro b' _
    apply xorSumInt_zero; intro c' _; simp [hne]

private theorem l3Add_assoc (a b c : Laurent3) :
    Laurent3Eq (l3Add (l3Add a b) c) (l3Add a (l3Add b c)) :=
  fun i j k => xor_assoc' (a.coeff i j k) (b.coeff i j k) (c.coeff i j k)

private theorem l3Add_comm (a b : Laurent3) :
    Laurent3Eq (l3Add a b) (l3Add b a) :=
  fun i j k => xor_comm' (a.coeff i j k) (b.coeff i j k)

private theorem l3Add_self (a : Laurent3) :
    Laurent3Eq (l3Add a a) l3Zero :=
  fun i j k => xor_self' (a.coeff i j k)

private theorem l3Zero_add (a : Laurent3) :
    Laurent3Eq (l3Add l3Zero a) a :=
  fun i j k => false_xor' (a.coeff i j k)

private theorem l3Add_zero (a : Laurent3) :
    Laurent3Eq (l3Add a l3Zero) a :=
  fun i j k => xor_false' (a.coeff i j k)

private theorem l3Mul_congr {f1 f2 g1 g2 : Laurent3}
    (hf : Laurent3Eq f1 f2) (hg : Laurent3Eq g1 g2) :
    Laurent3Eq (l3Mul f1 g1) (l3Mul f2 g2) := by
  intro i j k
  let B := f1.bound + f2.bound
  have h1 : (l3Mul f1 g1).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f1.coeff a b c && g1.coeff (i - a) (j - b) (k - c)))) := by
    change xorSumInt f1.bound (fun a => xorSumInt f1.bound (fun b => xorSumInt f1.bound (fun c =>
      f1.coeff a b c && g1.coeff (i - a) (j - b) (k - c)))) = _
    rw [← xorSumInt_bound_indep f1.bound B (Nat.le_add_right _ _)]
    · apply xorSumInt_congr; intro a _
      rw [← xorSumInt_bound_indep f1.bound B (Nat.le_add_right _ _)]
      · apply xorSumInt_congr; intro b _
        rw [← xorSumInt_bound_indep f1.bound B (Nat.le_add_right _ _)]
        intro c hc; rw [f1.vanish a b c (Or.inr (Or.inr hc))]; rfl
      · intro b hb
        apply xorSumInt_zero; intro c _; rw [f1.vanish a b c (Or.inr (Or.inl hb))]; rfl
    · intro a ha
      apply xorSumInt_zero; intro b _
      apply xorSumInt_zero; intro c _; rw [f1.vanish a b c (Or.inl ha)]; rfl
  have h2 : (l3Mul f2 g2).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f2.coeff a b c && g2.coeff (i - a) (j - b) (k - c)))) := by
    change xorSumInt f2.bound (fun a => xorSumInt f2.bound (fun b => xorSumInt f2.bound (fun c =>
      f2.coeff a b c && g2.coeff (i - a) (j - b) (k - c)))) = _
    rw [← xorSumInt_bound_indep f2.bound B (Nat.le_add_left _ _)]
    · apply xorSumInt_congr; intro a _
      rw [← xorSumInt_bound_indep f2.bound B (Nat.le_add_left _ _)]
      · apply xorSumInt_congr; intro b _
        rw [← xorSumInt_bound_indep f2.bound B (Nat.le_add_left _ _)]
        intro c hc; rw [f2.vanish a b c (Or.inr (Or.inr hc))]; rfl
      · intro b hb
        apply xorSumInt_zero; intro c _; rw [f2.vanish a b c (Or.inr (Or.inl hb))]; rfl
    · intro a ha
      apply xorSumInt_zero; intro b _
      apply xorSumInt_zero; intro c _; rw [f2.vanish a b c (Or.inl ha)]; rfl
  rw [h1, h2]
  apply xorSumInt_congr; intro a _
  apply xorSumInt_congr; intro b _
  apply xorSumInt_congr; intro c _
  rw [hf a b c, hg (i - a) (j - b) (k - c)]

private theorem l3One_mul (a : Laurent3) : Laurent3Eq (l3Mul l3One a) a := by
  intro i j k
  have h1 : l3Mul l3One a = l3Mul (l3Mono 0 0 0) a := rfl
  rw [h1, l3Mul_mono_left, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private theorem l3Left_distrib (a b c : Laurent3) :
    Laurent3Eq (l3Mul a (l3Add b c)) (l3Add (l3Mul a b) (l3Mul a c)) := by
  intro i j k
  change xorSumInt a.bound (fun x => xorSumInt a.bound (fun y => xorSumInt a.bound (fun z =>
    a.coeff x y z && xor (b.coeff (i - x) (j - y) (k - z)) (c.coeff (i - x) (j - y) (k - z))))) = _
  have hEq : (fun x => xorSumInt a.bound (fun y => xorSumInt a.bound (fun z =>
      a.coeff x y z && xor (b.coeff (i - x) (j - y) (k - z)) (c.coeff (i - x) (j - y) (k - z))))) =
      fun x => xor
        (xorSumInt a.bound (fun y => xorSumInt a.bound (fun z =>
          a.coeff x y z && b.coeff (i - x) (j - y) (k - z))))
        (xorSumInt a.bound (fun y => xorSumInt a.bound (fun z =>
          a.coeff x y z && c.coeff (i - x) (j - y) (k - z)))) := by
    funext x
    rw [← xorSumInt_add]
    congr 1; funext y
    rw [← xorSumInt_add]
    congr 1; funext z
    exact and_xor_left _ _ _
  rw [hEq, xorSumInt_add]
  rfl

private theorem l3Mul_comm (f g : Laurent3) : Laurent3Eq (l3Mul f g) (l3Mul g f) := by
  intro i j k
  let B := f.bound + g.bound + i.natAbs + j.natAbs + k.natAbs
  have hfB : f.bound ≤ B :=
    Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have h1 : (l3Mul f g).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) := by
    change xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
      f.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) = _
    rw [← xorSumInt_bound_indep f.bound B hfB]
    · apply xorSumInt_congr; intro a _
      rw [← xorSumInt_bound_indep f.bound B hfB]
      · apply xorSumInt_congr; intro b _
        rw [← xorSumInt_bound_indep f.bound B hfB]
        intro c hc; rw [f.vanish a b c (Or.inr (Or.inr hc))]; rfl
      · intro b hb
        apply xorSumInt_zero; intro c _; rw [f.vanish a b c (Or.inr (Or.inl hb))]; rfl
    · intro a ha
      apply xorSumInt_zero; intro b _
      apply xorSumInt_zero; intro c _; rw [f.vanish a b c (Or.inl ha)]; rfl
  rw [h1]
  have hBi : i.natAbs + g.bound ≤ B := by
    have h1' : i.natAbs + g.bound ≤ (f.bound + g.bound) + i.natAbs := by
      rw [Nat.add_comm i.natAbs g.bound]
      exact Nat.add_le_add_right (Nat.le_add_left g.bound f.bound) i.natAbs
    exact Nat.le_trans h1' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hBj : j.natAbs + g.bound ≤ B := by
    have h1' : j.natAbs + g.bound ≤ (f.bound + g.bound + i.natAbs) + j.natAbs := by
      rw [Nat.add_comm j.natAbs g.bound]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left g.bound f.bound) (Nat.le_add_right _ _)) j.natAbs
    exact Nat.le_trans h1' (Nat.le_add_right _ _)
  have hBk : k.natAbs + g.bound ≤ B := by
    rw [Nat.add_comm k.natAbs g.bound]
    exact Nat.add_le_add_right
      (Nat.le_trans (Nat.le_add_left g.bound f.bound)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) k.natAbs
  -- Rewrite inner sums via `xorSumInt_shift_neg`
  have hStep : xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
      f.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) =
      xorSumInt g.bound (fun a' => xorSumInt g.bound (fun b' => xorSumInt g.bound (fun c' =>
        g.coeff a' b' c' && f.coeff (i - a') (j - b') (k - c')))) := by
    have hA : (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) =
        fun a => (fun a' => xorSumInt g.bound (fun b' => xorSumInt g.bound (fun c' =>
          g.coeff a' b' c' && f.coeff (i - a') (j - b') (k - c')))) (i - a) := by
      funext a
      have hB' : (fun b => xorSumInt B (fun c =>
          f.coeff a b c && g.coeff (i - a) (j - b) (k - c))) =
          fun b => (fun b' => xorSumInt g.bound (fun c' =>
            g.coeff (i - a) b' c' && f.coeff (i - (i - a)) (j - b') (k - c'))) (j - b) := by
        funext b
        have hC' : (fun c => f.coeff a b c && g.coeff (i - a) (j - b) (k - c)) =
            fun c => (fun c' => g.coeff (i - a) (j - b) c' &&
              f.coeff (i - (i - a)) (j - (j - b)) (k - c')) (k - c) := by
          funext c
          dsimp only
          rw [Int.sub_sub_self, Int.sub_sub_self, Int.sub_sub_self, Bool.and_comm]
        rw [hC']
        exact xorSumInt_shift_neg g.bound B k hBk
          (fun c' => g.coeff (i - a) (j - b) c' && f.coeff (i - (i - a)) (j - (j - b)) (k - c'))
          (fun c' hc' => by rw [g.vanish (i - a) (j - b) c' (Or.inr (Or.inr hc'))]; rfl)
      rw [hB']
      exact xorSumInt_shift_neg g.bound B j hBj
        (fun b' => xorSumInt g.bound (fun c' =>
          g.coeff (i - a) b' c' && f.coeff (i - (i - a)) (j - b') (k - c')))
        (fun b' hb' => xorSumInt_zero _ _ (fun c' _ => by
          rw [g.vanish (i - a) b' c' (Or.inr (Or.inl hb'))]; rfl))
    rw [hA]
    exact xorSumInt_shift_neg g.bound B i hBi
      (fun a' => xorSumInt g.bound (fun b' => xorSumInt g.bound (fun c' =>
        g.coeff a' b' c' && f.coeff (i - a') (j - b') (k - c'))))
      (fun a' ha' => xorSumInt_zero _ _ (fun b' _ =>
        xorSumInt_zero _ _ (fun c' _ => by rw [g.vanish a' b' c' (Or.inl ha')]; rfl)))
  exact hStep

private theorem l3Mul_assoc (f g h : Laurent3) :
    Laurent3Eq (l3Mul (l3Mul f g) h) (l3Mul f (l3Mul g h)) := by
  intro i j k
  -- Expand LHS: `∑_{u,v,w ≤ f.bound+g.bound} (∑_{a,b,c ≤ f.bound} f(a,b,c) && g(u-a,v-b,w-c)) && h(i-u,j-v,k-w)`
  -- Pull `&& h(...)` inside, swap sums (Fubini), and translate `(u,v,w) ↦ (u-a, v-b, w-c)`!
  let B := f.bound + g.bound
  change xorSumInt B (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
    (xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
      f.coeff a b c && g.coeff (u - a) (v - b) (w - c))))) && h.coeff (i - u) (j - v) (k - w)))) =
    xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
      f.coeff a b c &&
        xorSumInt g.bound (fun u' => xorSumInt g.bound (fun v' => xorSumInt g.bound (fun w' =>
          g.coeff u' v' w' && h.coeff (i - a - u') (j - b - v') (k - c - w')))))))
  -- Step 1: distribute `&& h(i-u, j-v, k-w)` inside the inner triple sum
  have hDist : ∀ u v w,
      ((xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
        f.coeff a b c && g.coeff (u - a) (v - b) (w - c))))) && h.coeff (i - u) (j - v) (k - w)) =
      xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
        f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))))) := by
    intro u v w
    rw [← xorSumInt_and_right]
    apply xorSumInt_congr; intro a _
    rw [← xorSumInt_and_right]
    apply xorSumInt_congr; intro b _
    rw [← xorSumInt_and_right]
    apply xorSumInt_congr; intro c _
    exact Bool.and_assoc _ _ _
  have hSwap :
      xorSumInt B (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
        xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
          f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w)))))))) =
      xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
        f.coeff a b c &&
          xorSumInt B (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
            g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))))))) := by
    -- Swap `w` past `a, b, c`, then `v` past `a, b, c`, then `u` past `a, b, c`
    have hSwap1 : ∀ u v,
        xorSumInt B (fun w => xorSumInt f.bound (fun a => xorSumInt f.bound (fun b =>
          xorSumInt f.bound (fun c => f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w)))))) =
        xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
          xorSumInt B (fun w => f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w)))))) := by
      intro u v
      rw [xorSumInt_comm B f.bound]
      congr 1; funext a
      rw [xorSumInt_comm B f.bound]
      congr 1; funext b
      rw [xorSumInt_comm B f.bound]
    have hSwap2 : ∀ u,
        xorSumInt B (fun v => xorSumInt f.bound (fun a => xorSumInt f.bound (fun b =>
          xorSumInt f.bound (fun c => xorSumInt B (fun w =>
            f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))))))) =
        xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
          xorSumInt B (fun v => xorSumInt B (fun w =>
            f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))))))) := by
      intro u
      rw [xorSumInt_comm B f.bound]
      congr 1; funext a
      rw [xorSumInt_comm B f.bound]
      congr 1; funext b
      rw [xorSumInt_comm B f.bound]
    have hEq1 : (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
        xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
          f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w)))))))) =
        fun u => xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
          xorSumInt B (fun v => xorSumInt B (fun w =>
            f.coeff a b c && (g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))))))) := by
      funext u
      rw [← hSwap2 u]
      congr 1; funext v; exact hSwap1 u v
    rw [hEq1, xorSumInt_comm B f.bound]
    congr 1; funext a
    rw [xorSumInt_comm B f.bound]
    congr 1; funext b
    rw [xorSumInt_comm B f.bound]
    congr 1; funext c
    rw [← xorSumInt_and_left]
    congr 1; funext u
    rw [← xorSumInt_and_left]
    congr 1; funext v
    rw [← xorSumInt_and_left]
  have hStep1 :
      xorSumInt B (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
        (xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
          f.coeff a b c && g.coeff (u - a) (v - b) (w - c))))) && h.coeff (i - u) (j - v) (k - w)))) =
      xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
        f.coeff a b c &&
          xorSumInt B (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
            g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))))))) := by
    rw [← hSwap]
    apply xorSumInt_congr; intro u _
    apply xorSumInt_congr; intro v _
    apply xorSumInt_congr; intro w _
    exact hDist u v w
  rw [hStep1]
  -- Step 2: for each `(a, b, c)` with `|a|, |b|, |c| ≤ f.bound`, shift `(u, v, w)` by `(a, b, c)`
  apply xorSumInt_congr; intro a ha
  apply xorSumInt_congr; intro b hb
  apply xorSumInt_congr; intro c hc
  congr 1
  have haB : a.natAbs + g.bound ≤ B := Nat.add_le_add_right ha g.bound
  have hbB : b.natAbs + g.bound ≤ B := Nat.add_le_add_right hb g.bound
  have hcB : c.natAbs + g.bound ≤ B := Nat.add_le_add_right hc g.bound
  have hShiftU : (fun u => xorSumInt B (fun v => xorSumInt B (fun w =>
      g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w)))) =
      fun u => (fun u' => xorSumInt g.bound (fun v' => xorSumInt g.bound (fun w' =>
        g.coeff u' v' w' && h.coeff (i - a - u') (j - b - v') (k - c - w')))) (u - a) := by
    funext u
    have hShiftV : (fun v => xorSumInt B (fun w =>
        g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w))) =
        fun v => (fun v' => xorSumInt g.bound (fun w' =>
          g.coeff (u - a) v' w' && h.coeff (i - a - (u - a)) (j - b - v') (k - c - w'))) (v - b) := by
      funext v
      have hShiftW : (fun w => g.coeff (u - a) (v - b) (w - c) && h.coeff (i - u) (j - v) (k - w)) =
          fun w => (fun w' => g.coeff (u - a) (v - b) w' &&
            h.coeff (i - a - (u - a)) (j - b - (v - b)) (k - c - w')) (w - c) := by
        funext w
        have hEqI : i - a - (u - a) = i - u := by
          rw [Int.sub_sub, Int.add_comm a (u - a), Int.sub_add_cancel]
        have hEqJ : j - b - (v - b) = j - v := by
          rw [Int.sub_sub, Int.add_comm b (v - b), Int.sub_add_cancel]
        have hEqK : k - c - (w - c) = k - w := by
          rw [Int.sub_sub, Int.add_comm c (w - c), Int.sub_add_cancel]
        dsimp only
        rw [hEqI, hEqJ, hEqK]
      rw [hShiftW]
      exact xorSumInt_shift_pos g.bound B c hcB
        (fun w' => g.coeff (u - a) (v - b) w' &&
          h.coeff (i - a - (u - a)) (j - b - (v - b)) (k - c - w'))
        (fun w' hw' => by rw [g.vanish (u - a) (v - b) w' (Or.inr (Or.inr hw'))]; rfl)
    rw [hShiftV]
    exact xorSumInt_shift_pos g.bound B b hbB
      (fun v' => xorSumInt g.bound (fun w' =>
        g.coeff (u - a) v' w' && h.coeff (i - a - (u - a)) (j - b - v') (k - c - w')))
      (fun v' hv' => xorSumInt_zero _ _ (fun w' _ => by
        rw [g.vanish (u - a) v' w' (Or.inr (Or.inl hv'))]; rfl))
  rw [hShiftU]
  exact xorSumInt_shift_pos g.bound B a haB
    (fun u' => xorSumInt g.bound (fun v' => xorSumInt g.bound (fun w' =>
      g.coeff u' v' w' && h.coeff (i - a - u') (j - b - v') (k - c - w'))))
    (fun u' hu' => xorSumInt_zero _ _ (fun v' _ =>
      xorSumInt_zero _ _ (fun w' _ => by rw [g.vanish u' v' w' (Or.inl hu')]; rfl)))

private theorem hartogs_A2 (fx fy : Laurent3)
    (_h2x : Is2Var fx) (hx : IsLocX fx) (_h2y : Is2Var fy) (hy : IsLocY fy)
    (heq : Laurent3Eq fx fy) : IsPoly3 fx := by
  intro i j k h
  have h1 := hx i j k h
  have h2 := hy i j k (by rw [← heq i j k]; exact h)
  exact ⟨h2.1, h1.1, h1.2⟩

private theorem hartogs_A3 (fx fy fz : Laurent3)
    (hx : IsLocX fx) (hy : IsLocY fy) (_hz : IsLocZ fz)
    (heq1 : Laurent3Eq fx fy) (_heq2 : Laurent3Eq fy fz) : IsPoly3 fx := by
  intro i j k h
  have h1 := hx i j k h
  have h2 := hy i j k (by rw [← heq1 i j k]; exact h)
  exact ⟨h2.1, h1.1, h1.2⟩

/-! ### Part 3: Koszul Syzygy Bundle on `A^3 \ {0}` and Non-Local-Freeness at `0` -/

private def invX : Laurent3 := l3Mono (-1) 0 0
private def invY : Laurent3 := l3Mono 0 (-1) 0
private def invZ : Laurent3 := l3Mono 0 0 (-1)

private theorem isLocX_add {f g : Laurent3} (hf : IsLocX f) (hg : IsLocX g) : IsLocX (l3Add f g) := by
  intro i j k h
  change xor (f.coeff i j k) (g.coeff i j k) = true at h
  cases hf0 : f.coeff i j k
  · rw [hf0, false_xor'] at h; exact hg i j k h
  · exact hf i j k hf0

private theorem isLocY_add {f g : Laurent3} (hf : IsLocY f) (hg : IsLocY g) : IsLocY (l3Add f g) := by
  intro i j k h
  change xor (f.coeff i j k) (g.coeff i j k) = true at h
  cases hf0 : f.coeff i j k
  · rw [hf0, false_xor'] at h; exact hg i j k h
  · exact hf i j k hf0

private theorem isLocZ_add {f g : Laurent3} (hf : IsLocZ f) (hg : IsLocZ g) : IsLocZ (l3Add f g) := by
  intro i j k h
  change xor (f.coeff i j k) (g.coeff i j k) = true at h
  cases hf0 : f.coeff i j k
  · rw [hf0, false_xor'] at h; exact hg i j k h
  · exact hf i j k hf0

private theorem isLocX_mul_mono (a b c : Int) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {f : Laurent3} (hf : IsLocX f) : IsLocX (l3Mul (l3Mono a b c) f) := by
  intro i j k h
  rw [l3Mul_mono_left] at h
  rcases hf (i - a) (j - b) (k - c) h with ⟨hj, hk⟩
  constructor
  · have h1 := Int.add_nonneg hj hb
    rw [Int.sub_add_cancel] at h1; exact h1
  · have h2 := Int.add_nonneg hk hc
    rw [Int.sub_add_cancel] at h2; exact h2

private theorem isLocY_mul_mono (a b c : Int) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {f : Laurent3} (hf : IsLocY f) : IsLocY (l3Mul (l3Mono a b c) f) := by
  intro i j k h
  rw [l3Mul_mono_left] at h
  rcases hf (i - a) (j - b) (k - c) h with ⟨hi, hk⟩
  constructor
  · have h1 := Int.add_nonneg hi ha
    rw [Int.sub_add_cancel] at h1; exact h1
  · have h2 := Int.add_nonneg hk hc
    rw [Int.sub_add_cancel] at h2; exact h2

private theorem isLocZ_mul_mono (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : Laurent3} (hf : IsLocZ f) : IsLocZ (l3Mul (l3Mono a b c) f) := by
  intro i j k h
  rw [l3Mul_mono_left] at h
  rcases hf (i - a) (j - b) (k - c) h with ⟨hi, hj⟩
  constructor
  · have h1 := Int.add_nonneg hi ha
    rw [Int.sub_add_cancel] at h1; exact h1
  · have h2 := Int.add_nonneg hj hb
    rw [Int.sub_add_cancel] at h2; exact h2

private theorem l3Add_eq_zero_iff (u v : Laurent3) :
    Laurent3Eq (l3Add u v) l3Zero ↔ Laurent3Eq u v := by
  constructor
  · intro h i j k
    have hi := h i j k
    change xor (u.coeff i j k) (v.coeff i j k) = false at hi
    cases hu : u.coeff i j k <;> cases hv : v.coeff i j k <;> simp [hu, hv] at hi ⊢
  · intro h i j k
    change xor (u.coeff i j k) (v.coeff i j k) = false
    rw [h i j k, xor_self']

private theorem varX_mul_invX (f : Laurent3) : Laurent3Eq (l3Mul varX (l3Mul invX f)) f := by
  intro i j k
  rw [varX, invX, l3Mul_mono_left, l3Mul_mono_left]
  have hi : i - 1 - -1 = i := by rw [Int.sub_neg, Int.sub_add_cancel]
  rw [hi, Int.sub_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private theorem invX_mul_varX (f : Laurent3) : Laurent3Eq (l3Mul invX (l3Mul varX f)) f := by
  intro i j k
  rw [varX, invX, l3Mul_mono_left, l3Mul_mono_left]
  have hi : i - -1 - 1 = i := by rw [Int.sub_neg, Int.add_sub_cancel]
  rw [hi, Int.sub_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private theorem varY_mul_invY (f : Laurent3) : Laurent3Eq (l3Mul varY (l3Mul invY f)) f := by
  intro i j k
  rw [varY, invY, l3Mul_mono_left, l3Mul_mono_left]
  have hj : j - 1 - -1 = j := by rw [Int.sub_neg, Int.sub_add_cancel]
  rw [hj, Int.sub_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private theorem invY_mul_varY (f : Laurent3) : Laurent3Eq (l3Mul invY (l3Mul varY f)) f := by
  intro i j k
  rw [varY, invY, l3Mul_mono_left, l3Mul_mono_left]
  have hj : j - -1 - 1 = j := by rw [Int.sub_neg, Int.add_sub_cancel]
  rw [hj, Int.sub_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private theorem varZ_mul_invZ (f : Laurent3) : Laurent3Eq (l3Mul varZ (l3Mul invZ f)) f := by
  intro i j k
  rw [varZ, invZ, l3Mul_mono_left, l3Mul_mono_left]
  have hk : k - 1 - -1 = k := by rw [Int.sub_neg, Int.sub_add_cancel]
  rw [hk, Int.sub_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private theorem invZ_mul_varZ (f : Laurent3) : Laurent3Eq (l3Mul invZ (l3Mul varZ f)) f := by
  intro i j k
  rw [varZ, invZ, l3Mul_mono_left, l3Mul_mono_left]
  have hk : k - -1 - 1 = k := by rw [Int.sub_neg, Int.add_sub_cancel]
  rw [hk, Int.sub_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]

private def trivX : SyzygyTriv IsLocX where
  toPair := fun u => (u.b, u.c)
  toPair_mem := fun u => ⟨u.hb, u.hc⟩
  ofPair := fun p q hp hq =>
    { a := l3Mul invX (l3Add (l3Mul varY p) (l3Mul varZ q))
      b := p
      c := q
      ha := isLocX_mul_mono (-1) 0 0 (Int.le_refl 0) (Int.le_refl 0)
              (isLocX_add (isLocX_mul_mono 0 1 0 (by decide) (Int.le_refl 0) hp)
                          (isLocX_mul_mono 0 0 1 (Int.le_refl 0) (by decide) hq))
      hb := hp
      hc := hq
      rel := fun i j k => by
        change xor ((l3Mul varX (l3Mul invX (l3Add (l3Mul varY p) (l3Mul varZ q)))).coeff i j k)
          ((l3Add (l3Mul varY p) (l3Mul varZ q)).coeff i j k) = false
        rw [varX_mul_invX, xor_self'] }
  left_inv := fun u => by
    refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have hEq := (l3Add_eq_zero_iff _ _).mp u.rel
    intro i j k
    have h1 := l3Mul_congr (f1 := invX) (f2 := invX) (fun _ _ _ => rfl) hEq i j k
    rw [← h1, invX_mul_varX]
  right_inv := fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  toPair_add := fun _ _ _ _ hb hc => ⟨hb, hc⟩
  toPair_smul := fun _ _ _ _ _ hb hc => ⟨hb, hc⟩

private def trivY : SyzygyTriv IsLocY where
  toPair := fun u => (u.a, u.c)
  toPair_mem := fun u => ⟨u.ha, u.hc⟩
  ofPair := fun p q hp hq =>
    { a := p
      b := l3Mul invY (l3Add (l3Mul varX p) (l3Mul varZ q))
      c := q
      ha := hp
      hb := isLocY_mul_mono 0 (-1) 0 (Int.le_refl 0) (Int.le_refl 0)
              (isLocY_add (isLocY_mul_mono 1 0 0 (by decide) (Int.le_refl 0) hp)
                          (isLocY_mul_mono 0 0 1 (Int.le_refl 0) (by decide) hq))
      hc := hq
      rel := fun i j k => by
        change xor ((l3Mul varX p).coeff i j k)
          (xor ((l3Mul varY (l3Mul invY (l3Add (l3Mul varX p) (l3Mul varZ q)))).coeff i j k)
               ((l3Mul varZ q).coeff i j k)) = false
        rw [varY_mul_invY]
        change xor ((l3Mul varX p).coeff i j k)
          (xor (xor ((l3Mul varX p).coeff i j k) ((l3Mul varZ q).coeff i j k))
               ((l3Mul varZ q).coeff i j k)) = false
        rw [xor_assoc', xor_self', xor_false', xor_self'] }
  left_inv := fun u => by
    refine ⟨fun _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
    have hEq : Laurent3Eq (l3Mul varY u.b) (l3Add (l3Mul varX u.a) (l3Mul varZ u.c)) := by
      intro i j k
      have hr := u.rel i j k
      change xor ((l3Mul varX u.a).coeff i j k)
        (xor ((l3Mul varY u.b).coeff i j k) ((l3Mul varZ u.c).coeff i j k)) = false at hr
      change (l3Mul varY u.b).coeff i j k =
        xor ((l3Mul varX u.a).coeff i j k) ((l3Mul varZ u.c).coeff i j k)
      cases ha : (l3Mul varX u.a).coeff i j k <;>
      cases hb : (l3Mul varY u.b).coeff i j k <;>
      cases hc : (l3Mul varZ u.c).coeff i j k <;> simp [ha, hb, hc] at hr ⊢
    intro i j k
    have h1 := l3Mul_congr (f1 := invY) (f2 := invY) (fun _ _ _ => rfl) hEq i j k
    rw [← h1, invY_mul_varY]
  right_inv := fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  toPair_add := fun _ _ _ ha _ hc => ⟨ha, hc⟩
  toPair_smul := fun _ _ _ _ ha _ hc => ⟨ha, hc⟩

private def trivZ : SyzygyTriv IsLocZ where
  toPair := fun u => (u.a, u.b)
  toPair_mem := fun u => ⟨u.ha, u.hb⟩
  ofPair := fun p q hp hq =>
    { a := p
      b := q
      c := l3Mul invZ (l3Add (l3Mul varX p) (l3Mul varY q))
      ha := hp
      hb := hq
      hc := isLocZ_mul_mono 0 0 (-1) (Int.le_refl 0) (Int.le_refl 0)
              (isLocZ_add (isLocZ_mul_mono 1 0 0 (by decide) (Int.le_refl 0) hp)
                          (isLocZ_mul_mono 0 1 0 (Int.le_refl 0) (by decide) hq))
      rel := fun i j k => by
        change xor ((l3Mul varX p).coeff i j k)
          (xor ((l3Mul varY q).coeff i j k)
               ((l3Mul varZ (l3Mul invZ (l3Add (l3Mul varX p) (l3Mul varY q)))).coeff i j k)) = false
        rw [varZ_mul_invZ]
        change xor ((l3Mul varX p).coeff i j k)
          (xor ((l3Mul varY q).coeff i j k)
               (xor ((l3Mul varX p).coeff i j k) ((l3Mul varY q).coeff i j k))) = false
        cases (l3Mul varX p).coeff i j k <;> cases (l3Mul varY q).coeff i j k <;> rfl }
  left_inv := fun u => by
    refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    have hEq : Laurent3Eq (l3Mul varZ u.c) (l3Add (l3Mul varX u.a) (l3Mul varY u.b)) := by
      intro i j k
      have hr := u.rel i j k
      change xor ((l3Mul varX u.a).coeff i j k)
        (xor ((l3Mul varY u.b).coeff i j k) ((l3Mul varZ u.c).coeff i j k)) = false at hr
      change (l3Mul varZ u.c).coeff i j k =
        xor ((l3Mul varX u.a).coeff i j k) ((l3Mul varY u.b).coeff i j k)
      cases ha : (l3Mul varX u.a).coeff i j k <;>
      cases hb : (l3Mul varY u.b).coeff i j k <;>
      cases hc : (l3Mul varZ u.c).coeff i j k <;> simp [ha, hb, hc] at hr ⊢
    intro i j k
    have h1 := l3Mul_congr (f1 := invZ) (f2 := invZ) (fun _ _ _ => rfl) hEq i j k
    rw [← h1, invZ_mul_varZ]
  right_inv := fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  toPair_add := fun _ _ _ ha hb _ => ⟨ha, hb⟩
  toPair_smul := fun _ _ _ _ ha hb _ => ⟨ha, hb⟩

/-! ### Constant & Degree-1 Coefficient Extraction for Non-2-Generation at the Origin -/

private theorem isPoly3_zero : IsPoly3 l3Zero := fun _ _ _ h => Bool.noConfusion h

private theorem isPoly3_mono (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsPoly3 (l3Mono a b c) := by
  intro i j k h
  have hEq : i = a ∧ j = b ∧ k = c := of_decide_eq_true h
  rcases hEq with ⟨rfl, rfl, rfl⟩
  exact ⟨ha, hb, hc⟩

private theorem isPoly3_mul {f g : Laurent3} (hf : IsPoly3 f) (hg : IsPoly3 g) :
    IsPoly3 (l3Mul f g) := by
  intro i j k h
  -- Contrapositive: if any of `i, j, k < 0`, every term in `l3Mul f g` is `false`
  have hNonneg : ∀ (x : Int), ¬ (0 ≤ x) → ∀ a : Int, (0 ≤ a → 0 ≤ x - a → False) := by
    intro x hx a ha hxa
    have h1 := Int.add_nonneg hxa ha
    rw [Int.sub_add_cancel] at h1
    exact hx h1
  have hTerm : ∀ a b c : Int, (¬ (0 ≤ i) ∨ ¬ (0 ≤ j) ∨ ¬ (0 ≤ k)) →
      (f.coeff a b c && g.coeff (i - a) (j - b) (k - c)) = false := by
    intro a b c hneg
    cases hf0 : f.coeff a b c
    · rfl
    · cases hg0 : g.coeff (i - a) (j - b) (k - c)
      · rfl
      · rcases hf a b c hf0 with ⟨ha, hb, hc⟩
        rcases hg (i - a) (j - b) (k - c) hg0 with ⟨hia, hjb, hkc⟩
        rcases hneg with hi | hj | hk
        · exact absurd hia (fun hh => hNonneg i hi a ha hh)
        · exact absurd hjb (fun hh => hNonneg j hj b hb hh)
        · exact absurd hkc (fun hh => hNonneg k hk c hc hh)
  have hGoal : ¬ (¬ (0 ≤ i) ∨ ¬ (0 ≤ j) ∨ ¬ (0 ≤ k)) := by
    intro hneg
    have hZ : (l3Mul f g).coeff i j k = false := by
      change xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
        f.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) = false
      apply xorSumInt_zero; intro a _
      apply xorSumInt_zero; intro b _
      apply xorSumInt_zero; intro c _
      exact hTerm a b c hneg
    rw [hZ] at h
    exact Bool.noConfusion h
  have hDec : ∀ x : Int, 0 ≤ x ∨ ¬ (0 ≤ x) := fun x =>
    if h : 0 ≤ x then Or.inl h else Or.inr h
  rcases hDec i with hi | hi
  · rcases hDec j with hj | hj
    · rcases hDec k with hk | hk
      · exact ⟨hi, hj, hk⟩
      · exact absurd (Or.inr (Or.inr hk)) hGoal
    · exact absurd (Or.inr (Or.inl hj)) hGoal
  · exact absurd (Or.inl hi) hGoal

private theorem isPoly3_pow {f : Laurent3} (hf : IsPoly3 f) (N : Nat) : IsPoly3 (l3Pow f N) := by
  induction N with
  | zero => exact isPoly3_mono 0 0 0 (Int.le_refl 0) (Int.le_refl 0) (Int.le_refl 0)
  | succ n ih => exact isPoly3_mul hf ih

private theorem int_eq_zero_of_nonneg_neg {a : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ 0 - a) : a = 0 := by
  rw [Int.zero_sub] at h2
  have h3 : a ≤ 0 := by
    have := Int.neg_le_neg h2
    rw [Int.neg_neg, Int.neg_zero] at this
    exact this
  exact Int.le_antisymm h3 h1

private theorem isPoly3_mul_coeff000 {f g : Laurent3} (hf : IsPoly3 f) (hg : IsPoly3 g) :
    (l3Mul f g).coeff 0 0 0 = (f.coeff 0 0 0 && g.coeff 0 0 0) := by
  change xorSumInt f.bound (fun a => xorSumInt f.bound (fun b => xorSumInt f.bound (fun c =>
    f.coeff a b c && g.coeff (0 - a) (0 - b) (0 - c)))) = _
  rw [xorSumInt_single f.bound 0 (Nat.zero_le _)]
  · rw [xorSumInt_single f.bound 0 (Nat.zero_le _)]
    · rw [xorSumInt_single f.bound 0 (Nat.zero_le _)]
      · rfl
      · intro c hne
        cases hf0 : f.coeff 0 0 c
        · rfl
        · cases hg0 : g.coeff (0 - 0) (0 - 0) (0 - c)
          · rfl
          · exact absurd (int_eq_zero_of_nonneg_neg (hf 0 0 c hf0).2.2 (hg _ _ _ hg0).2.2) hne
    · intro b hne
      apply xorSumInt_zero; intro c _
      cases hf0 : f.coeff 0 b c
      · rfl
      · cases hg0 : g.coeff (0 - 0) (0 - b) (0 - c)
        · rfl
        · exact absurd (int_eq_zero_of_nonneg_neg (hf 0 b c hf0).2.1 (hg _ _ _ hg0).2.1) hne
  · intro a hne
    apply xorSumInt_zero; intro b _
    apply xorSumInt_zero; intro c _
    cases hf0 : f.coeff a b c
    · rfl
    · cases hg0 : g.coeff (0 - a) (0 - b) (0 - c)
      · rfl
      · exact absurd (int_eq_zero_of_nonneg_neg (hf a b c hf0).1 (hg _ _ _ hg0).1) hne

private theorem isPoly3_pow_coeff000 {f : Laurent3} (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true)
    (N : Nat) : (l3Pow f N).coeff 0 0 0 = true := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change (l3Mul f (l3Pow f n)).coeff 0 0 0 = true
    rw [isPoly3_mul_coeff000 hf (isPoly3_pow hf n), hf0, ih]
    rfl

private theorem int_eq_zero_or_one_of_bounds {a : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ 1 - a) :
    a = 0 ∨ a = 1 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ m =>
      cases m with
      | zero => exact Or.inr rfl
      | succ k =>
        exfalso
        have hlt : ¬ (0 ≤ (1 : Int) - Int.ofNat (k + 2)) := by
          have hEq : (1 : Int) - Int.ofNat (k + 2) = Int.negSucc k := by
            change Int.ofNat 1 - Int.ofNat (k + 2) = Int.negSucc k
            rw [← Int.neg_sub]
            have hSub := Int.ofNat_sub (Nat.succ_le_succ (Nat.zero_le (k + 1)))
            change Int.ofNat (k + 1) = Int.ofNat (k + 2) - Int.ofNat 1 at hSub
            rw [← hSub]
            rfl
          rw [hEq]
          exact Int.not_le.mpr (Int.negSucc_lt_zero k)
        exact hlt h2
  | negSucc n =>
    exact absurd h1 (Int.not_le.mpr (Int.negSucc_lt_zero n))

private theorem isPoly3_mul_coeff100 {p q : Laurent3} (hp : IsPoly3 p) (hq : IsPoly3 q)
    (hq0 : q.coeff 0 0 0 = false) :
    (l3Mul p q).coeff 1 0 0 = (p.coeff 0 0 0 && q.coeff 1 0 0) := by
  change xorSumInt p.bound (fun a => xorSumInt p.bound (fun b => xorSumInt p.bound (fun c =>
    p.coeff a b c && q.coeff (1 - a) (0 - b) (0 - c)))) = _
  rw [xorSumInt_single p.bound 0 (Nat.zero_le _)]
  · rw [xorSumInt_single p.bound 0 (Nat.zero_le _)]
    · rw [xorSumInt_single p.bound 0 (Nat.zero_le _)]
      · rfl
      · intro c hne
        cases hp0 : p.coeff 0 0 c
        · rfl
        · cases hq' : q.coeff (1 - 0) (0 - 0) (0 - c)
          · rfl
          · exact absurd (int_eq_zero_of_nonneg_neg (hp 0 0 c hp0).2.2 (hq _ _ _ hq').2.2) hne
    · intro b hne
      apply xorSumInt_zero; intro c _
      cases hp0 : p.coeff 0 b c
      · rfl
      · cases hq' : q.coeff (1 - 0) (0 - b) (0 - c)
        · rfl
        · exact absurd (int_eq_zero_of_nonneg_neg (hp 0 b c hp0).2.1 (hq _ _ _ hq').2.1) hne
  · intro a hne
    apply xorSumInt_zero; intro b _
    apply xorSumInt_zero; intro c _
    cases hp0 : p.coeff a b c
    · rfl
    · cases hq' : q.coeff (1 - a) (0 - b) (0 - c)
      · rfl
      · have hbc : b = 0 ∧ c = 0 :=
          ⟨int_eq_zero_of_nonneg_neg (hp a b c hp0).2.1 (hq _ _ _ hq').2.1,
           int_eq_zero_of_nonneg_neg (hp a b c hp0).2.2 (hq _ _ _ hq').2.2⟩
        rcases int_eq_zero_or_one_of_bounds (hp a b c hp0).1 (hq _ _ _ hq').1 with rfl | rfl
        · exact absurd rfl hne
        · rcases hbc with ⟨rfl, rfl⟩
          change q.coeff 0 0 0 = true at hq'
          rw [hq0] at hq'
          exact Bool.noConfusion hq'

private theorem isPoly3_mul_coeff010 {p q : Laurent3} (hp : IsPoly3 p) (hq : IsPoly3 q)
    (hq0 : q.coeff 0 0 0 = false) :
    (l3Mul p q).coeff 0 1 0 = (p.coeff 0 0 0 && q.coeff 0 1 0) := by
  change xorSumInt p.bound (fun a => xorSumInt p.bound (fun b => xorSumInt p.bound (fun c =>
    p.coeff a b c && q.coeff (0 - a) (1 - b) (0 - c)))) = _
  rw [xorSumInt_single p.bound 0 (Nat.zero_le _)]
  · rw [xorSumInt_single p.bound 0 (Nat.zero_le _)]
    · rw [xorSumInt_single p.bound 0 (Nat.zero_le _)]
      · rfl
      · intro c hne
        cases hp0 : p.coeff 0 0 c
        · rfl
        · cases hq' : q.coeff (0 - 0) (1 - 0) (0 - c)
          · rfl
          · exact absurd (int_eq_zero_of_nonneg_neg (hp 0 0 c hp0).2.2 (hq _ _ _ hq').2.2) hne
    · intro b hne
      apply xorSumInt_zero; intro c _
      cases hp0 : p.coeff 0 b c
      · rfl
      · cases hq' : q.coeff (0 - 0) (1 - b) (0 - c)
        · rfl
        · have hc : c = 0 := int_eq_zero_of_nonneg_neg (hp 0 b c hp0).2.2 (hq _ _ _ hq').2.2
          rcases int_eq_zero_or_one_of_bounds (hp 0 b c hp0).2.1 (hq _ _ _ hq').2.1 with rfl | rfl
          · exact absurd rfl hne
          · subst hc
            change q.coeff 0 0 0 = true at hq'
            rw [hq0] at hq'
            exact Bool.noConfusion hq'
  · intro a hne
    apply xorSumInt_zero; intro b _
    apply xorSumInt_zero; intro c _
    cases hp0 : p.coeff a b c
    · rfl
    · cases hq' : q.coeff (0 - a) (1 - b) (0 - c)
      · rfl
      · exact absurd (int_eq_zero_of_nonneg_neg (hp a b c hp0).1 (hq _ _ _ hq').1) hne

private theorem syzygy_const_zero (u : Syzygy3 IsPoly3) :
    u.a.coeff 0 0 0 = false ∧ u.b.coeff 0 0 0 = false ∧ u.c.coeff 0 0 0 = false := by
  have hNeg : ∀ (g : Laurent3), IsPoly3 g → ∀ i j k : Int,
      (¬ (0 ≤ i) ∨ ¬ (0 ≤ j) ∨ ¬ (0 ≤ k)) → g.coeff i j k = false := by
    intro g hg i j k hneg
    cases h0 : g.coeff i j k
    · rfl
    · rcases hg i j k h0 with ⟨hi, hj, hk⟩
      rcases hneg with h | h | h
      · exact absurd hi h
      · exact absurd hj h
      · exact absurd hk h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := u.rel 1 0 0
    change xor ((l3Mul varX u.a).coeff 1 0 0)
      (xor ((l3Mul varY u.b).coeff 1 0 0) ((l3Mul varZ u.c).coeff 1 0 0)) = false at h1
    rw [varX, varY, varZ, l3Mul_mono_left, l3Mul_mono_left, l3Mul_mono_left] at h1
    have hb : u.b.coeff (1 - 0) (0 - 1) (0 - 0) = false :=
      hNeg u.b u.hb _ _ _ (Or.inr (Or.inl (by decide)))
    have hc : u.c.coeff (1 - 0) (0 - 0) (0 - 1) = false :=
      hNeg u.c u.hc _ _ _ (Or.inr (Or.inr (by decide)))
    rw [hb, hc, xor_false', xor_false'] at h1
    exact h1
  · have h1 := u.rel 0 1 0
    change xor ((l3Mul varX u.a).coeff 0 1 0)
      (xor ((l3Mul varY u.b).coeff 0 1 0) ((l3Mul varZ u.c).coeff 0 1 0)) = false at h1
    rw [varX, varY, varZ, l3Mul_mono_left, l3Mul_mono_left, l3Mul_mono_left] at h1
    have ha : u.a.coeff (0 - 1) (1 - 0) (0 - 0) = false :=
      hNeg u.a u.ha _ _ _ (Or.inl (by decide))
    have hc : u.c.coeff (0 - 0) (1 - 0) (0 - 1) = false :=
      hNeg u.c u.hc _ _ _ (Or.inr (Or.inr (by decide)))
    rw [ha, hc, false_xor', xor_false'] at h1
    exact h1
  · have h1 := u.rel 0 0 1
    change xor ((l3Mul varX u.a).coeff 0 0 1)
      (xor ((l3Mul varY u.b).coeff 0 0 1) ((l3Mul varZ u.c).coeff 0 0 1)) = false at h1
    rw [varX, varY, varZ, l3Mul_mono_left, l3Mul_mono_left, l3Mul_mono_left] at h1
    have ha : u.a.coeff (0 - 1) (0 - 0) (1 - 0) = false :=
      hNeg u.a u.ha _ _ _ (Or.inl (by decide))
    have hb : u.b.coeff (0 - 0) (0 - 1) (1 - 0) = false :=
      hNeg u.b u.hb _ _ _ (Or.inr (Or.inl (by decide)))
    rw [ha, hb, false_xor', false_xor'] at h1
    exact h1

private theorem f2_rank2_cannot_span_3 :
    ∀ (w11 w12 w13 w21 w22 w23 c11 c12 c21 c22 c31 c32 : Bool),
      ¬ (xor (c11 && w11) (c12 && w21) = true ∧
         xor (c11 && w12) (c12 && w22) = false ∧
         xor (c11 && w13) (c12 && w23) = false ∧
         xor (c21 && w11) (c22 && w21) = false ∧
         xor (c21 && w12) (c22 && w22) = true ∧
         xor (c21 && w13) (c22 && w23) = false ∧
         xor (c31 && w11) (c32 && w21) = false ∧
         xor (c31 && w12) (c32 && w22) = false ∧
         xor (c31 && w13) (c32 && w23) = true) := by
  decide

private theorem not_locally_free_rank2_at_origin (f : Laurent3)
    (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true) :
    ¬ ∃ (u1 u2 : Syzygy3 IsPoly3),
        InRfSpan2 f u1 u2 koszulV1_a koszulV1_b koszulV1_c ∧
        InRfSpan2 f u1 u2 koszulV2_a koszulV2_b koszulV2_c ∧
        InRfSpan2 f u1 u2 koszulV3_a koszulV3_b koszulV3_c := by
  rintro ⟨u1, u2, ⟨N1, p11, p12, hp11, hp12, _, hb1, hc1⟩,
                  ⟨N2, p21, p22, hp21, hp22, _, hb2, hc2⟩,
                  ⟨N3, p31, p32, hp31, hp32, _, hb3, hc3⟩⟩
  rcases syzygy_const_zero u1 with ⟨_, hu1b0, hu1c0⟩
  rcases syzygy_const_zero u2 with ⟨_, hu2b0, hu2c0⟩
  have hV1_b : (l3Mul (l3Pow f N1) koszulV1_b).coeff 1 0 0 = true := by
    unfold koszulV1_b varX
    rw [isPoly3_mul_coeff100 (isPoly3_pow hf N1) (isPoly3_mono 1 0 0 (by decide) (Int.le_refl 0) (Int.le_refl 0)) rfl,
        isPoly3_pow_coeff000 hf hf0 N1]
    rfl
  have hV1_c1 : (l3Mul (l3Pow f N1) koszulV1_c).coeff 1 0 0 = false := by
    unfold koszulV1_c
    rw [isPoly3_mul_coeff100 (isPoly3_pow hf N1) isPoly3_zero rfl]; exact Bool.and_false _
  have hV1_c2 : (l3Mul (l3Pow f N1) koszulV1_c).coeff 0 1 0 = false := by
    unfold koszulV1_c
    rw [isPoly3_mul_coeff010 (isPoly3_pow hf N1) isPoly3_zero rfl]; exact Bool.and_false _
  have hV2_b : (l3Mul (l3Pow f N2) koszulV2_b).coeff 1 0 0 = false := by
    unfold koszulV2_b
    rw [isPoly3_mul_coeff100 (isPoly3_pow hf N2) isPoly3_zero rfl]; exact Bool.and_false _
  have hV2_c1 : (l3Mul (l3Pow f N2) koszulV2_c).coeff 1 0 0 = true := by
    unfold koszulV2_c varX
    rw [isPoly3_mul_coeff100 (isPoly3_pow hf N2) (isPoly3_mono 1 0 0 (by decide) (Int.le_refl 0) (Int.le_refl 0)) rfl,
        isPoly3_pow_coeff000 hf hf0 N2]
    rfl
  have hV2_c2 : (l3Mul (l3Pow f N2) koszulV2_c).coeff 0 1 0 = false := by
    unfold koszulV2_c varX
    rw [isPoly3_mul_coeff010 (isPoly3_pow hf N2) (isPoly3_mono 1 0 0 (by decide) (Int.le_refl 0) (Int.le_refl 0)) rfl]
    exact Bool.and_false _
  have hV3_b : (l3Mul (l3Pow f N3) koszulV3_b).coeff 1 0 0 = false := by
    unfold koszulV3_b varZ
    rw [isPoly3_mul_coeff100 (isPoly3_pow hf N3) (isPoly3_mono 0 0 1 (Int.le_refl 0) (Int.le_refl 0) (by decide)) rfl]
    exact Bool.and_false _
  have hV3_c1 : (l3Mul (l3Pow f N3) koszulV3_c).coeff 1 0 0 = false := by
    unfold koszulV3_c varY
    rw [isPoly3_mul_coeff100 (isPoly3_pow hf N3) (isPoly3_mono 0 1 0 (Int.le_refl 0) (by decide) (Int.le_refl 0)) rfl]
    exact Bool.and_false _
  have hV3_c2 : (l3Mul (l3Pow f N3) koszulV3_c).coeff 0 1 0 = true := by
    unfold koszulV3_c varY
    rw [isPoly3_mul_coeff010 (isPoly3_pow hf N3) (isPoly3_mono 0 1 0 (Int.le_refl 0) (by decide) (Int.le_refl 0)) rfl,
        isPoly3_pow_coeff000 hf hf0 N3]
    rfl
  have e11 : xor (p11.coeff 0 0 0 && u1.b.coeff 1 0 0) (p12.coeff 0 0 0 && u2.b.coeff 1 0 0) = true := by
    have h := hb1 1 0 0
    change _ = xor ((l3Mul p11 u1.b).coeff 1 0 0) ((l3Mul p12 u2.b).coeff 1 0 0) at h
    rw [isPoly3_mul_coeff100 hp11 u1.hb hu1b0, isPoly3_mul_coeff100 hp12 u2.hb hu2b0, hV1_b] at h
    exact h.symm
  have e12 : xor (p11.coeff 0 0 0 && u1.c.coeff 1 0 0) (p12.coeff 0 0 0 && u2.c.coeff 1 0 0) = false := by
    have h := hc1 1 0 0
    change _ = xor ((l3Mul p11 u1.c).coeff 1 0 0) ((l3Mul p12 u2.c).coeff 1 0 0) at h
    rw [isPoly3_mul_coeff100 hp11 u1.hc hu1c0, isPoly3_mul_coeff100 hp12 u2.hc hu2c0, hV1_c1] at h
    exact h.symm
  have e13 : xor (p11.coeff 0 0 0 && u1.c.coeff 0 1 0) (p12.coeff 0 0 0 && u2.c.coeff 0 1 0) = false := by
    have h := hc1 0 1 0
    change _ = xor ((l3Mul p11 u1.c).coeff 0 1 0) ((l3Mul p12 u2.c).coeff 0 1 0) at h
    rw [isPoly3_mul_coeff010 hp11 u1.hc hu1c0, isPoly3_mul_coeff010 hp12 u2.hc hu2c0, hV1_c2] at h
    exact h.symm
  have e21 : xor (p21.coeff 0 0 0 && u1.b.coeff 1 0 0) (p22.coeff 0 0 0 && u2.b.coeff 1 0 0) = false := by
    have h := hb2 1 0 0
    change _ = xor ((l3Mul p21 u1.b).coeff 1 0 0) ((l3Mul p22 u2.b).coeff 1 0 0) at h
    rw [isPoly3_mul_coeff100 hp21 u1.hb hu1b0, isPoly3_mul_coeff100 hp22 u2.hb hu2b0, hV2_b] at h
    exact h.symm
  have e22 : xor (p21.coeff 0 0 0 && u1.c.coeff 1 0 0) (p22.coeff 0 0 0 && u2.c.coeff 1 0 0) = true := by
    have h := hc2 1 0 0
    change _ = xor ((l3Mul p21 u1.c).coeff 1 0 0) ((l3Mul p22 u2.c).coeff 1 0 0) at h
    rw [isPoly3_mul_coeff100 hp21 u1.hc hu1c0, isPoly3_mul_coeff100 hp22 u2.hc hu2c0, hV2_c1] at h
    exact h.symm
  have e23 : xor (p21.coeff 0 0 0 && u1.c.coeff 0 1 0) (p22.coeff 0 0 0 && u2.c.coeff 0 1 0) = false := by
    have h := hc2 0 1 0
    change _ = xor ((l3Mul p21 u1.c).coeff 0 1 0) ((l3Mul p22 u2.c).coeff 0 1 0) at h
    rw [isPoly3_mul_coeff010 hp21 u1.hc hu1c0, isPoly3_mul_coeff010 hp22 u2.hc hu2c0, hV2_c2] at h
    exact h.symm
  have e31 : xor (p31.coeff 0 0 0 && u1.b.coeff 1 0 0) (p32.coeff 0 0 0 && u2.b.coeff 1 0 0) = false := by
    have h := hb3 1 0 0
    change _ = xor ((l3Mul p31 u1.b).coeff 1 0 0) ((l3Mul p32 u2.b).coeff 1 0 0) at h
    rw [isPoly3_mul_coeff100 hp31 u1.hb hu1b0, isPoly3_mul_coeff100 hp32 u2.hb hu2b0, hV3_b] at h
    exact h.symm
  have e32 : xor (p31.coeff 0 0 0 && u1.c.coeff 1 0 0) (p32.coeff 0 0 0 && u2.c.coeff 1 0 0) = false := by
    have h := hc3 1 0 0
    change _ = xor ((l3Mul p31 u1.c).coeff 1 0 0) ((l3Mul p32 u2.c).coeff 1 0 0) at h
    rw [isPoly3_mul_coeff100 hp31 u1.hc hu1c0, isPoly3_mul_coeff100 hp32 u2.hc hu2c0, hV3_c1] at h
    exact h.symm
  have e33 : xor (p31.coeff 0 0 0 && u1.c.coeff 0 1 0) (p32.coeff 0 0 0 && u2.c.coeff 0 1 0) = true := by
    have h := hc3 0 1 0
    change _ = xor ((l3Mul p31 u1.c).coeff 0 1 0) ((l3Mul p32 u2.c).coeff 0 1 0) at h
    rw [isPoly3_mul_coeff010 hp31 u1.hc hu1c0, isPoly3_mul_coeff010 hp32 u2.hc hu2c0, hV3_c2] at h
    exact h.symm
  exact f2_rank2_cannot_span_3
    (u1.b.coeff 1 0 0) (u1.c.coeff 1 0 0) (u1.c.coeff 0 1 0)
    (u2.b.coeff 1 0 0) (u2.c.coeff 1 0 0) (u2.c.coeff 0 1 0)
    (p11.coeff 0 0 0) (p12.coeff 0 0 0)
    (p21.coeff 0 0 0) (p22.coeff 0 0 0)
    (p31.coeff 0 0 0) (p32.coeff 0 0 0)
    ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩

private theorem koszul_generators_valid :
    IsPoly3 koszulV1_a ∧ IsPoly3 koszulV1_b ∧ IsPoly3 koszulV1_c ∧
    Laurent3Eq (l3Add (l3Mul varX koszulV1_a) (l3Add (l3Mul varY koszulV1_b) (l3Mul varZ koszulV1_c))) l3Zero ∧
    IsPoly3 koszulV2_a ∧ IsPoly3 koszulV2_b ∧ IsPoly3 koszulV2_c ∧
    Laurent3Eq (l3Add (l3Mul varX koszulV2_a) (l3Add (l3Mul varY koszulV2_b) (l3Mul varZ koszulV2_c))) l3Zero ∧
    IsPoly3 koszulV3_a ∧ IsPoly3 koszulV3_b ∧ IsPoly3 koszulV3_c ∧
    Laurent3Eq (l3Add (l3Mul varX koszulV3_a) (l3Add (l3Mul varY koszulV3_b) (l3Mul varZ koszulV3_c))) l3Zero := by
  refine ⟨isPoly3_mono 0 1 0 (Int.le_refl 0) (by decide) (Int.le_refl 0),
          isPoly3_mono 1 0 0 (by decide) (Int.le_refl 0) (Int.le_refl 0),
          isPoly3_zero, ?_,
          isPoly3_mono 0 0 1 (Int.le_refl 0) (Int.le_refl 0) (by decide),
          isPoly3_zero,
          isPoly3_mono 1 0 0 (by decide) (Int.le_refl 0) (Int.le_refl 0), ?_,
          isPoly3_zero,
          isPoly3_mono 0 0 1 (Int.le_refl 0) (Int.le_refl 0) (by decide),
          isPoly3_mono 0 1 0 (Int.le_refl 0) (by decide) (Int.le_refl 0), ?_⟩
  · intro i j k
    change xor ((l3Mul varX varY).coeff i j k)
      (xor ((l3Mul varY varX).coeff i j k) ((l3Mul varZ l3Zero).coeff i j k)) = false
    rw [l3Mul_comm varY varX i j k, varZ, l3Mul_mono_left]
    change xor ((l3Mul varX varY).coeff i j k) (xor ((l3Mul varX varY).coeff i j k) false) = false
    rw [xor_false', xor_self']
  · intro i j k
    change xor ((l3Mul varX varZ).coeff i j k)
      (xor ((l3Mul varY l3Zero).coeff i j k) ((l3Mul varZ varX).coeff i j k)) = false
    rw [l3Mul_comm varZ varX i j k, varY, l3Mul_mono_left]
    change xor ((l3Mul varX varZ).coeff i j k) (xor false ((l3Mul varX varZ).coeff i j k)) = false
    rw [false_xor', xor_self']
  · intro i j k
    change xor ((l3Mul varX l3Zero).coeff i j k)
      (xor ((l3Mul varY varZ).coeff i j k) ((l3Mul varZ varY).coeff i j k)) = false
    rw [l3Mul_comm varZ varY i j k, varX, l3Mul_mono_left]
    change xor false (xor ((l3Mul varY varZ).coeff i j k) ((l3Mul varY varZ).coeff i j k)) = false
    rw [false_xor', xor_self']

end OMA.P_mo_484404

theorem OMA.solution : type_of% @OMA.S_mo_484404.main := by
  refine ⟨fun f hIso V0 r s =>
            ⟨OMA.P_mo_484404.pushforward_triv_of_preimage_triv f hIso V0 r,
             OMA.P_mo_484404.pullbackFreeHom_inj f hIso V0 r s,
             OMA.P_mo_484404.pullbackFreeHom_surj f hIso V0 r s⟩,
          ⟨fun a b c =>
             ⟨OMA.P_mo_484404.l3Add_assoc a b c,
              OMA.P_mo_484404.l3Add_comm a b,
              OMA.P_mo_484404.l3Add_self a,
              OMA.P_mo_484404.l3Mul_comm a b,
              OMA.P_mo_484404.l3Mul_assoc a b c,
              OMA.P_mo_484404.l3One_mul a,
              OMA.P_mo_484404.l3Left_distrib a b c⟩,
           OMA.P_mo_484404.hartogs_A2,
           OMA.P_mo_484404.hartogs_A3⟩,
          ⟨⟨OMA.P_mo_484404.trivX⟩,
           ⟨OMA.P_mo_484404.trivY⟩,
           ⟨OMA.P_mo_484404.trivZ⟩,
           fun sx sy sz ha1 hb1 hc1 ha2 hb2 hc2 =>
             ⟨OMA.P_mo_484404.hartogs_A3 sx.a sy.a sz.a sx.ha sy.ha sz.ha ha1 ha2,
              OMA.P_mo_484404.hartogs_A3 sx.b sy.b sz.b sx.hb sy.hb sz.hb hb1 hb2,
              OMA.P_mo_484404.hartogs_A3 sx.c sy.c sz.c sx.hc sy.hc sz.hc hc1 hc2⟩,
           OMA.P_mo_484404.koszul_generators_valid,
           OMA.P_mo_484404.not_locally_free_rank2_at_origin⟩⟩
