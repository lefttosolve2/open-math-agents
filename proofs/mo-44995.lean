import OMAStatements.S_mo_44995

namespace OMA.P_mo_44995

open OMA.S_mo_44995

/-! ### Reusable Module and Finite-Sum Lemmas -/

private theorem mod_add_right_neg {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {R : CRing} (M : RMod R) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_hom_zero {R : CRing} {M N : RMod R} (f : M.Carrier → N.Carrier)
    (hadd : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  have h := hadd M.zero M.zero
  rw [M.zero_add] at h
  have h1 : N.add (f M.zero) (f M.zero) = N.add (f M.zero) N.zero := by
    rw [N.add_zero]; exact h.symm
  exact mod_add_left_cancel N h1

private theorem alg_zero_mul {R : CRing} (A : RAlg R) (a : A.Carrier) :
    A.mul A.zero a = A.zero :=
  mod_hom_zero (M := A.toRMod) (N := A.toRMod) (fun x => A.mul x a)
    (fun x y => A.right_distrib x y a)

private theorem cap_kron_zero_left {R : CRing} {A : RAlg R} (P : CapPairing R A) (h : P.H.Carrier) :
    P.kron A.zero h = R.zero :=
  mod_hom_zero (M := A.toRMod) (N := baseRMod R) (fun a => P.kron a h)
    (fun a b => P.kron_add_left a b h)

private theorem cap_kron_zero_right {R : CRing} {A : RAlg R} (P : CapPairing R A) (a : A.Carrier) :
    P.kron a P.H.zero = R.zero :=
  mod_hom_zero (M := P.H) (N := baseRMod R) (fun h => P.kron a h)
    (fun h1 h2 => P.kron_add_right a h1 h2)

private theorem finSum_map {R : CRing} {M N : RMod R} (f : M.Carrier → N.Carrier)
    (hadd : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    ∀ {n : Nat} (g : Fin n → M.Carrier),
      f (finSum M g) = finSum N (fun i => f (g i))
  | 0, _ => mod_hom_zero f hadd
  | _ + 1, g => by
    change f (M.add (g ⟨0, _⟩) (finSum M (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))) =
      N.add (f (g ⟨0, _⟩)) (finSum N (fun i => f (g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))
    rw [hadd, finSum_map f hadd]

private theorem finSum_congr {R : CRing} (M : RMod R) :
    ∀ {n : Nat} {f g : Fin n → M.Carrier}, (∀ i, f i = g i) → finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    change M.add (f ⟨0, _⟩) (finSum M _) = M.add (g ⟨0, _⟩) (finSum M _)
    rw [h ⟨0, _⟩, finSum_congr M (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

private theorem finSum_zero {R : CRing} (M : RMod R) :
    ∀ {n : Nat}, finSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by
    change M.add M.zero (finSum M (fun _ => M.zero)) = M.zero
    rw [M.zero_add, finSum_zero M]

private theorem finSum_add {R : CRing} (M : RMod R) :
    ∀ {n : Nat} (f g : Fin n → M.Carrier),
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | _ + 1, f, g => by
    change M.add (M.add (f ⟨0, _⟩) (g ⟨0, _⟩))
        (finSum M (fun i => M.add (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))) =
      M.add (M.add (f ⟨0, _⟩) (finSum M _)) (M.add (g ⟨0, _⟩) (finSum M _))
    rw [finSum_add M]
    rw [M.add_assoc (f ⟨0, _⟩), ← M.add_assoc (g ⟨0, _⟩), M.add_comm (g ⟨0, _⟩),
      M.add_assoc (finSum M _), ← M.add_assoc (f ⟨0, _⟩)]

private theorem finSum_smul {R : CRing} (M : RMod R) (r : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      finSum M (fun i => M.smul r (f i)) = M.smul r (finSum M f) :=
  fun f => (finSum_map (M := M) (N := M) (M.smul r) (M.smul_add r) f).symm

private theorem finSum_single {R : CRing} (M : RMod R) :
    ∀ {n : Nat} (j : Fin n) (x : M.Carrier),
      finSum M (fun k : Fin n => if k = j then x else M.zero) = x
  | 0, j, _ => Fin.elim0 j
  | n + 1, ⟨0, _⟩, x => by
    change M.add (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then x else M.zero)
      (finSum M (fun i : Fin n => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then x else M.zero)) = x
    have h0 : (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then x else M.zero) = x :=
      if_pos rfl
    have hrest : finSum M (fun i : Fin n => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then x else M.zero) = M.zero := by
      rw [finSum_congr M (g := fun _ => M.zero) (fun i => by
        apply if_neg
        intro h
        have hv := congrArg Fin.val h
        exact Nat.succ_ne_zero i.1 hv)]
      exact finSum_zero M
    rw [h0, hrest, M.add_zero]
  | n + 1, ⟨j + 1, hj⟩, x => by
    change M.add (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨j + 1, hj⟩ then x else M.zero)
      (finSum M (fun i : Fin n => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨j + 1, hj⟩ then x else M.zero)) = x
    have h0 : (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨j + 1, hj⟩ then x else M.zero) = M.zero := by
      apply if_neg
      intro h
      have hv := congrArg Fin.val h
      exact Nat.zero_ne_add_one j hv
    have hrest : finSum M (fun i : Fin n => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨j + 1, hj⟩ then x else M.zero) =
        finSum M (fun i : Fin n => if i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩ then x else M.zero) := by
      apply finSum_congr M
      intro i
      by_cases h : i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      · subst h
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg]
        intro h'
        apply h
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val h'))
    rw [h0, M.zero_add, hrest, finSum_single M ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x]

private theorem finSum_eval {R : CRing} (M : RMod R) {m : Nat} (k : Fin m) :
    ∀ {n : Nat} (g : Fin n → Fin m → M.Carrier),
      finSum (finPowMod M m) g k = finSum M (fun i => g i k) :=
  fun g => finSum_map (M := finPowMod M m) (N := M) (fun v => v k) (fun _ _ => rfl) g

/-! ### Part 1: H*(B)-Module Equivariance of Homology Leray-Hirsch -/

private theorem part1 (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n)
    (b : D.HB.Carrier) (e : D.hE.H.Carrier) (j : Fin n) :
    homLHMap D S (D.hE.cap (D.pStar.toFun b) e) j = D.hB.cap b (homLHMap D S e j) := by
  unfold homLHMap
  rw [← D.hE.cap_mul, ← D.pStar_central b (S.c j), D.hE.cap_mul, D.proj_formula]

/-! ### Part 2: Fiber Inclusion Compatibility -/

private theorem part2 (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n)
    (f : D.hF.H.Carrier) (j : Fin n) :
    homLHMap D S (D.iLower.toFun f) j =
      D.hB.H.smul (D.hF.kron (D.iStar.toFun (S.c j)) f) D.ptB := by
  unfold homLHMap
  rw [← D.fiber_cap, D.pLower_iLower, ← D.hF.kron_cap, D.HF.one_mul]

/-! ### Part 3: Exact Kronecker Duality between Cohomology and Homology Leray-Hirsch -/

private theorem part3 (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n)
    (b : Fin n → D.HB.Carrier) (e : D.hE.H.Carrier) :
    D.hE.kron (cohomLHMap D S b) e =
      finSum (baseRMod R) (fun j => D.hB.kron (b j) (homLHMap D S e j)) := by
  unfold cohomLHMap
  rw [finSum_map (M := D.HE.toRMod) (N := baseRMod R) (fun a => D.hE.kron a e)
    (fun a1 a2 => D.hE.kron_add_left a1 a2 e)]
  apply finSum_congr (baseRMod R)
  intro j
  rw [D.hE.kron_cap, D.kron_p]
  rfl

/-! ### Part 4: Homology <-> Cohomology Leray-Hirsch Isomorphism Duality -/

private theorem cohomLHMap_add {R : CRing} (D : FiberBundleDatum R) {n : Nat}
    (S : LerayHirschSection D n) (b1 b2 : Fin n → D.HB.Carrier) :
    cohomLHMap D S ((finPowMod D.HB.toRMod n).add b1 b2) =
      D.HE.add (cohomLHMap D S b1) (cohomLHMap D S b2) := by
  unfold cohomLHMap
  rw [← finSum_add D.HE.toRMod]
  apply finSum_congr D.HE.toRMod
  intro j
  change D.HE.mul (D.pStar.toFun (D.HB.add (b1 j) (b2 j))) (S.c j) =
    D.HE.add (D.HE.mul (D.pStar.toFun (b1 j)) (S.c j)) (D.HE.mul (D.pStar.toFun (b2 j)) (S.c j))
  rw [D.pStar.map_add, D.HE.right_distrib]

private theorem cohomLHMap_smul {R : CRing} (D : FiberBundleDatum R) {n : Nat}
    (S : LerayHirschSection D n) (r : R.Carrier) (b : Fin n → D.HB.Carrier) :
    cohomLHMap D S ((finPowMod D.HB.toRMod n).smul r b) =
      D.HE.smul r (cohomLHMap D S b) := by
  unfold cohomLHMap
  rw [← finSum_smul D.HE.toRMod r]
  apply finSum_congr D.HE.toRMod
  intro j
  change D.HE.mul (D.pStar.toFun (D.HB.smul r (b j))) (S.c j) =
    D.HE.smul r (D.HE.mul (D.pStar.toFun (b j)) (S.c j))
  rw [D.pStar.map_smul, D.HE.smul_mul_assoc]

private theorem homLHMap_add {R : CRing} (D : FiberBundleDatum R) {n : Nat}
    (S : LerayHirschSection D n) (e1 e2 : D.hE.H.Carrier) :
    homLHMap D S (D.hE.H.add e1 e2) =
      (finPowMod D.hB.H n).add (homLHMap D S e1) (homLHMap D S e2) := by
  funext j
  unfold homLHMap
  rw [D.hE.cap_add_right, D.pLower.map_add]

private theorem homLHMap_smul {R : CRing} (D : FiberBundleDatum R) {n : Nat}
    (S : LerayHirschSection D n) (r : R.Carrier) (e : D.hE.H.Carrier) :
    homLHMap D S (D.hE.H.smul r e) =
      (finPowMod D.hB.H n).smul r (homLHMap D S e) := by
  funext j
  unfold homLHMap
  rw [D.hE.cap_smul_right, D.pLower.map_smul]

private theorem part4 (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n) :
    (DualReflexive D.hB → DualReflexive D.hE →
      (∃ eCoh : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier, ∀ b, eCoh b = cohomLHMap D S b) →
      ∃ eHom : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier),
        ∀ e, eHom e = homLHMap D S e) ∧
    (CohDualReflexive D.hB → CohDualReflexive D.hE →
      (∃ eHom : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier), ∀ e, eHom e = homLHMap D S e) →
      ∃ eCoh : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier,
        ∀ b, eCoh b = cohomLHMap D S b) := by
  constructor
  · -- (a) Cohomology Leray-Hirsch => Homology Leray-Hirsch
    rintro rB rE ⟨eCoh, heCoh⟩
    have hsymm_add : ∀ a1 a2 : D.HE.Carrier,
        eCoh.symm (D.HE.add a1 a2) =
          (finPowMod D.HB.toRMod n).add (eCoh.symm a1) (eCoh.symm a2) := by
      intro a1 a2
      apply eCoh.injective
      rw [eCoh.apply_symm_apply, heCoh, cohomLHMap_add, ← heCoh, ← heCoh,
        eCoh.apply_symm_apply, eCoh.apply_symm_apply]
    have hsymm_smul : ∀ (r : R.Carrier) (a : D.HE.Carrier),
        eCoh.symm (D.HE.smul r a) =
          (finPowMod D.HB.toRMod n).smul r (eCoh.symm a) := by
      intro r a
      apply eCoh.injective
      rw [eCoh.apply_symm_apply, heCoh, cohomLHMap_smul, ← heCoh, eCoh.apply_symm_apply]
    let mkLam : (Fin n → D.hB.H.Carrier) → RModHom D.HE.toRMod (baseRMod R) := fun x =>
      { toFun := fun a => finSum (baseRMod R) (fun j => D.hB.kron (eCoh.symm a j) (x j))
        map_add := fun a1 a2 => by
          rw [hsymm_add, ← finSum_add (baseRMod R)]
          apply finSum_congr (baseRMod R)
          intro j
          exact D.hB.kron_add_left (eCoh.symm a1 j) (eCoh.symm a2 j) (x j)
        map_smul := fun r a => by
          rw [hsymm_smul, ← finSum_smul (baseRMod R) r]
          apply finSum_congr (baseRMod R)
          intro j
          exact D.hB.kron_smul_left r (eCoh.symm a j) (x j) }
    let invHom : (Fin n → D.hB.H.Carrier) → D.hE.H.Carrier := fun x => rE.repr (mkLam x)
    refine ⟨{
      toFun := homLHMap D S
      invFun := invHom
      left_inv := fun e => by
        apply rE.kron_ext
        intro a
        change D.hE.kron a (rE.repr (mkLam (homLHMap D S e))) = D.hE.kron a e
        rw [rE.kron_repr]
        change finSum (baseRMod R) (fun j => D.hB.kron (eCoh.symm a j) (homLHMap D S e j)) =
          D.hE.kron a e
        rw [← part3 R D n S (eCoh.symm a) e, ← heCoh, eCoh.apply_symm_apply]
      right_inv := fun x => by
        funext j
        apply rB.kron_ext
        intro b
        let singleB : Fin n → D.HB.Carrier := fun k => if k = j then b else D.HB.zero
        have hcohom : cohomLHMap D S singleB = D.HE.mul (D.pStar.toFun b) (S.c j) := by
          unfold cohomLHMap
          have hcongr : (fun k => D.HE.mul (D.pStar.toFun (singleB k)) (S.c k)) =
              (fun k => if k = j then D.HE.mul (D.pStar.toFun b) (S.c j) else D.HE.zero) := by
            funext k
            by_cases hk : k = j
            · subst hk
              change D.HE.mul (D.pStar.toFun (if k = k then b else D.HB.zero)) (S.c k) =
                if k = k then D.HE.mul (D.pStar.toFun b) (S.c k) else D.HE.zero
              rw [if_pos rfl, if_pos rfl]
            · change D.HE.mul (D.pStar.toFun (if k = j then b else D.HB.zero)) (S.c k) =
                if k = j then D.HE.mul (D.pStar.toFun b) (S.c j) else D.HE.zero
              rw [if_neg hk, if_neg hk,
                mod_hom_zero (M := D.HB.toRMod) (N := D.HE.toRMod) D.pStar.toFun D.pStar.map_add,
                alg_zero_mul]
          rw [hcongr, finSum_single D.HE.toRMod j]
        have hstep : D.hB.kron b (homLHMap D S (invHom x) j) =
            D.hE.kron (eCoh singleB) (invHom x) := by
          rw [heCoh, hcohom, D.hE.kron_cap, D.kron_p]
          rfl
        rw [hstep]
        change D.hE.kron (eCoh singleB) (rE.repr (mkLam x)) = D.hB.kron b (x j)
        rw [rE.kron_repr]
        change finSum (baseRMod R) (fun k => D.hB.kron (eCoh.symm (eCoh singleB) k) (x k)) =
          D.hB.kron b (x j)
        rw [eCoh.symm_apply_apply]
        have hcongr2 : (fun k => D.hB.kron (singleB k) (x k)) =
            (fun k => if k = j then D.hB.kron b (x j) else R.zero) := by
          funext k
          by_cases hk : k = j
          · subst hk
            change D.hB.kron (if k = k then b else D.HB.zero) (x k) =
              if k = k then D.hB.kron b (x k) else R.zero
            rw [if_pos rfl, if_pos rfl]
          · change D.hB.kron (if k = j then b else D.HB.zero) (x k) =
              if k = j then D.hB.kron b (x j) else R.zero
            rw [if_neg hk, if_neg hk, cap_kron_zero_left]
        rw [hcongr2, finSum_single (baseRMod R) j]
    }, fun _ => rfl⟩
  · -- (b) Homology Leray-Hirsch => Cohomology Leray-Hirsch
    rintro cB cE ⟨eHom, heHom⟩
    have hsymm_add : ∀ x1 x2 : Fin n → D.hB.H.Carrier,
        eHom.symm ((finPowMod D.hB.H n).add x1 x2) =
          D.hE.H.add (eHom.symm x1) (eHom.symm x2) := by
      intro x1 x2
      apply eHom.injective
      rw [eHom.apply_symm_apply, heHom, homLHMap_add, ← heHom, ← heHom,
        eHom.apply_symm_apply, eHom.apply_symm_apply]
    have hsymm_smul : ∀ (r : R.Carrier) (x : Fin n → D.hB.H.Carrier),
        eHom.symm ((finPowMod D.hB.H n).smul r x) =
          D.hE.H.smul r (eHom.symm x) := by
      intro r x
      apply eHom.injective
      rw [eHom.apply_symm_apply, heHom, homLHMap_smul, ← heHom, eHom.apply_symm_apply]
    let singleH : Fin n → D.hB.H.Carrier → (Fin n → D.hB.H.Carrier) :=
      fun j y k => if k = j then y else D.hB.H.zero
    have hsingle_add : ∀ (j : Fin n) (y1 y2 : D.hB.H.Carrier),
        singleH j (D.hB.H.add y1 y2) =
          (finPowMod D.hB.H n).add (singleH j y1) (singleH j y2) := by
      intro j y1 y2
      funext k
      by_cases hk : k = j
      · change (if k = j then D.hB.H.add y1 y2 else D.hB.H.zero) =
          D.hB.H.add (if k = j then y1 else D.hB.H.zero) (if k = j then y2 else D.hB.H.zero)
        rw [if_pos hk, if_pos hk, if_pos hk]
      · change (if k = j then D.hB.H.add y1 y2 else D.hB.H.zero) =
          D.hB.H.add (if k = j then y1 else D.hB.H.zero) (if k = j then y2 else D.hB.H.zero)
        rw [if_neg hk, if_neg hk, if_neg hk, D.hB.H.zero_add]
    have hsingle_smul : ∀ (j : Fin n) (r : R.Carrier) (y : D.hB.H.Carrier),
        singleH j (D.hB.H.smul r y) =
          (finPowMod D.hB.H n).smul r (singleH j y) := by
      intro j r y
      funext k
      by_cases hk : k = j
      · change (if k = j then D.hB.H.smul r y else D.hB.H.zero) =
          D.hB.H.smul r (if k = j then y else D.hB.H.zero)
        rw [if_pos hk, if_pos hk]
      · change (if k = j then D.hB.H.smul r y else D.hB.H.zero) =
          D.hB.H.smul r (if k = j then y else D.hB.H.zero)
        rw [if_neg hk, if_neg hk,
          mod_hom_zero (M := D.hB.H) (N := D.hB.H) (D.hB.H.smul r) (D.hB.H.smul_add r)]
    let mkMu : D.HE.Carrier → Fin n → RModHom D.hB.H (baseRMod R) := fun a j =>
      { toFun := fun y => D.hE.kron a (eHom.symm (singleH j y))
        map_add := fun y1 y2 => by
          rw [hsingle_add, hsymm_add, D.hE.kron_add_right]
        map_smul := fun r y => by
          rw [hsingle_smul, hsymm_smul, D.hE.kron_smul_right] }
    let invCoh : D.HE.Carrier → (Fin n → D.HB.Carrier) := fun a j => cB.reprCoh (mkMu a j)
    refine ⟨{
      toFun := cohomLHMap D S
      invFun := invCoh
      left_inv := fun b => by
        funext j
        apply cB.kron_ext_left
        intro y
        change D.hB.kron (cB.reprCoh (mkMu (cohomLHMap D S b) j)) y = D.hB.kron (b j) y
        rw [cB.kron_reprCoh]
        change D.hE.kron (cohomLHMap D S b) (eHom.symm (singleH j y)) = D.hB.kron (b j) y
        rw [part3 R D n S b (eHom.symm (singleH j y))]
        have hcongr : (fun k => D.hB.kron (b k) (homLHMap D S (eHom.symm (singleH j y)) k)) =
            (fun k => if k = j then D.hB.kron (b j) y else R.zero) := by
          funext k
          rw [← heHom, eHom.apply_symm_apply]
          by_cases hk : k = j
          · subst hk
            change D.hB.kron (b k) (if k = k then y else D.hB.H.zero) =
              if k = k then D.hB.kron (b k) y else R.zero
            rw [if_pos rfl, if_pos rfl]
          · change D.hB.kron (b k) (if k = j then y else D.hB.H.zero) =
              if k = j then D.hB.kron (b j) y else R.zero
            rw [if_neg hk, if_neg hk, cap_kron_zero_right]
        rw [hcongr, finSum_single (baseRMod R) j]
      right_inv := fun a => by
        apply cE.kron_ext_left
        intro e
        rw [part3 R D n S (invCoh a) e]
        have hcongr : (fun j => D.hB.kron (invCoh a j) (homLHMap D S e j)) =
            (fun j => D.hE.kron a (eHom.symm (singleH j (homLHMap D S e j)))) := by
          funext j
          exact cB.kron_reprCoh (mkMu a j) (homLHMap D S e j)
        rw [hcongr,
          ← finSum_map (M := D.hE.H) (N := baseRMod R) (fun h => D.hE.kron a h)
            (fun h1 h2 => D.hE.kron_add_right a h1 h2)]
        have hsum_e : finSum D.hE.H (fun j => eHom.symm (singleH j (homLHMap D S e j))) = e := by
          apply eHom.injective
          rw [heHom, finSum_map (M := D.hE.H) (N := finPowMod D.hB.H n) (homLHMap D S) (homLHMap_add D S)]
          funext k
          rw [finSum_eval D.hB.H k]
          have hcongr2 : (fun j => homLHMap D S (eHom.symm (singleH j (homLHMap D S e j))) k) =
              (fun j => if j = k then homLHMap D S e k else D.hB.H.zero) := by
            funext j
            rw [← heHom, eHom.apply_symm_apply]
            by_cases hjk : j = k
            · subst hjk
              change (if j = j then homLHMap D S e j else D.hB.H.zero) =
                if j = j then homLHMap D S e j else D.hB.H.zero
              rfl
            · have hkj : k ≠ j := fun h => hjk h.symm
              change (if k = j then homLHMap D S e j else D.hB.H.zero) =
                if j = k then homLHMap D S e k else D.hB.H.zero
              rw [if_neg hkj, if_neg hjk]
          rw [hcongr2, finSum_single D.hB.H k, heHom]
        rw [hsum_e]
    }, fun _ => rfl⟩

/-! ### Part 5a: Positive Witness — Twisted Hirzebruch CP^1-Bundle F_1 -> S^2 -/

private def hirzSection : LerayHirschSection hirzebruchDatum 2 where
  c := fun j => if j.1 = 0 then ((1, 0), (0, 0)) else ((0, 0), (1, 0))
  gamma := fun j => if j.1 = 0 then (1, 0) else (0, 1)
  dual_basis := fun j k => by
    match j, k with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  cohom_expand := fun a => Prod.ext (by simp [finSum]) (by simp [finSum])
  hom_expand := fun f => Prod.ext (by simp [finSum]) (by simp [finSum])

private theorem part5a :
    ((∃ S : LerayHirschSection hirzebruchDatum 2,
        (∃ eCoh : (Fin 2 → hirzebruchDatum.HB.Carrier) ≃ hirzebruchDatum.HE.Carrier,
          ∀ b, eCoh b = cohomLHMap hirzebruchDatum S b) ∧
        (∃ eHom : hirzebruchDatum.hE.H.Carrier ≃ (Fin 2 → hirzebruchDatum.hB.H.Carrier),
          ∀ e, eHom e = homLHMap hirzebruchDatum S e)) ∧
      ¬ ∃ phi : RAlgHom hirzAlg prodS2S2Alg,
          (∀ a, a.1.1 = 0 → (phi.toFun a).1.1 = 0) ∧
          ∃ inv : RAlgHom prodS2S2Alg hirzAlg,
            (∀ a, inv.toFun (phi.toFun a) = a) ∧ (∀ b, phi.toFun (inv.toFun b) = b)) := by
  constructor
  · refine ⟨hirzSection, ?_, ?_⟩
    · refine ⟨{
        toFun := cohomLHMap hirzebruchDatum hirzSection
        invFun := fun a j => if j.1 = 0 then a.1 else a.2
        left_inv := fun b => by
          funext j
          match j with
          | ⟨0, _⟩ =>
            exact Prod.ext (by simp [cohomLHMap, finSum, hirzSection])
              (by simp [cohomLHMap, finSum, hirzSection])
          | ⟨1, _⟩ =>
            exact Prod.ext (by simp [cohomLHMap, finSum, hirzSection])
              (by simp [cohomLHMap, finSum, hirzSection])
        right_inv := fun a =>
          Prod.ext
            (Prod.ext (by simp [cohomLHMap, finSum, hirzSection])
              (by simp [cohomLHMap, finSum, hirzSection]))
            (Prod.ext (by simp [cohomLHMap, finSum, hirzSection])
              (by simp [cohomLHMap, finSum, hirzSection]))
      }, fun _ => rfl⟩
    · refine ⟨{
        toFun := homLHMap hirzebruchDatum hirzSection
        invFun := fun x => (x ⟨0, by decide⟩, x ⟨1, by decide⟩)
        left_inv := fun e =>
          Prod.ext
            (Prod.ext (by simp [homLHMap, hirzSection]) (by simp [homLHMap, hirzSection]))
            (Prod.ext (by simp [homLHMap, hirzSection]) (by simp [homLHMap, hirzSection]))
        right_inv := fun x => by
          funext j
          match j with
          | ⟨0, _⟩ =>
            exact Prod.ext (by simp [homLHMap, hirzSection]) (by simp [homLHMap, hirzSection])
          | ⟨1, _⟩ =>
            exact Prod.ext (by simp [homLHMap, hirzSection]) (by simp [homLHMap, hirzSection])
      }, fun _ => rfl⟩
  · -- Genuine non-product: c^2 = bc is indivisible by 2 in H*(F_1), whereas every square in augIdeal(H*(S^2 x S^2)) is even
    rintro ⟨phi, haug, inv, hleft, _⟩
    let c : hirzAlg.Carrier := ((0, 0), (1, 0))
    have hc0 : (phi.toFun c).1.1 = 0 := haug c rfl
    let z : prodS2S2Alg.Carrier := ((0, 0), (0, (phi.toFun c).1.2 * (phi.toFun c).2.1))
    have hsq : phi.toFun (hirzAlg.mul c c) = prodS2S2Alg.smul 2 z := by
      rw [phi.map_mul]
      apply Prod.ext
      · exact Prod.ext (by simp [hc0, z]) (by simp [hc0, z])
      · apply Prod.ext (by simp [hc0, z])
        change (phi.toFun c).1.1 * (phi.toFun c).2.2 + (phi.toFun c).1.2 * (phi.toFun c).2.1 +
            (phi.toFun c).2.1 * (phi.toFun c).1.2 + (phi.toFun c).2.2 * (phi.toFun c).1.1 =
          2 * ((phi.toFun c).1.2 * (phi.toFun c).2.1)
        rw [hc0, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero,
          Int.mul_comm (phi.toFun c).2.1 (phi.toFun c).1.2]
        omega
    have hinv : hirzAlg.mul c c = hirzAlg.smul 2 (inv.toFun z) := by
      rw [← hleft (hirzAlg.mul c c), hsq, inv.map_smul]
    have h22 := congrArg (fun u : hirzAlg.Carrier => u.2.2) hinv
    change (1 : Int) = 2 * (inv.toFun z).2.2 at h22
    omega

/-! ### Part 5b: Negative Witness — Hopf Fibration S^1 -> S^3 -> S^2 -/

private theorem part5b :
    (LerayHirschSection hopfDatum 2 → False) ∧
    ¬ ∃ f : RModHom hopfDatum.hE.H (finPowMod hopfDatum.hB.H 2),
        ∀ y : Fin 2 → hopfDatum.hB.H.Carrier, ∃ x : hopfDatum.hE.H.Carrier, f.toFun x = y := by
  constructor
  · intro S
    have hexp := congrArg Prod.snd (S.cohom_expand (0, 1))
    simp [finSum] at hexp
  · rintro ⟨f, hsurj⟩
    let e1 : Fin 2 → Int × Int := fun j => if j.1 = 0 then (1, 0) else (0, 0)
    let e2 : Fin 2 → Int × Int := fun j => if j.1 = 0 then (0, 1) else (0, 0)
    let e3 : Fin 2 → Int × Int := fun j => if j.1 = 0 then (0, 0) else (1, 0)
    obtain ⟨⟨a1, b1⟩, h1⟩ := hsurj e1
    obtain ⟨⟨a2, b2⟩, h2⟩ := hsurj e2
    obtain ⟨⟨a3, b3⟩, h3⟩ := hsurj e3
    have hf0 : f.toFun (0, 0) = fun _ => (0, 0) :=
      mod_hom_zero (M := hopfDatum.hE.H) (N := finPowMod hopfDatum.hB.H 2) f.toFun f.map_add
    have hlin : ∀ (c1 c2 c3 : Int),
        c1 * a1 + c2 * a2 + c3 * a3 = 0 →
        c1 * b1 + c2 * b2 + c3 * b3 = 0 →
        c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
      intro c1 c2 c3 ha hb
      have hcomb : hopfDatum.hE.H.add
          (hopfDatum.hE.H.add (hopfDatum.hE.H.smul c1 (a1, b1)) (hopfDatum.hE.H.smul c2 (a2, b2)))
          (hopfDatum.hE.H.smul c3 (a3, b3)) = (0, 0) :=
        Prod.ext ha hb
      have hmap := congrArg f.toFun hcomb
      rw [f.map_add, f.map_add, f.map_smul, f.map_smul, f.map_smul, h1, h2, h3, hf0] at hmap
      have h01 := congrArg (fun g : Fin 2 → Int × Int => (g ⟨0, by decide⟩).1) hmap
      have h02 := congrArg (fun g : Fin 2 → Int × Int => (g ⟨0, by decide⟩).2) hmap
      have h11 := congrArg (fun g : Fin 2 → Int × Int => (g ⟨1, by decide⟩).1) hmap
      simp [e1, e2, e3] at h01 h02 h11
      exact ⟨h01, h02, h11⟩
    have hdet : a1 * b2 - a2 * b1 = 0 := by
      have hswap : ∀ x y z : Int, x * (y * z) = z * (y * x) := fun x y z => by
        rw [Int.mul_comm y z, ← Int.mul_assoc, Int.mul_comm x z, Int.mul_assoc, Int.mul_comm x y]
      have hc := hlin (a2 * b3 - a3 * b2) (a3 * b1 - a1 * b3) (a1 * b2 - a2 * b1)
        (by simp only [Int.sub_mul, Int.mul_assoc]; rw [hswap a2 b3 a1, hswap a3 b2 a1, hswap a3 b1 a2]; omega)
        (by simp only [Int.sub_mul, Int.mul_assoc]; rw [Int.mul_comm b3 b1, Int.mul_comm b2 b1, Int.mul_comm b3 b2]; omega)
      exact hc.2.2
    have hb12 : b1 = 0 ∧ b2 = 0 := by
      have hc := hlin b2 (-b1) 0
        (by simp only [Int.neg_mul, Int.zero_mul, Int.add_zero]; rw [Int.mul_comm b2 a1, Int.mul_comm b1 a2]; omega)
        (by simp only [Int.neg_mul, Int.zero_mul, Int.add_zero]; rw [Int.mul_comm b2 b1]; omega)
      exact ⟨by omega, hc.1⟩
    have ha12 : a1 = 0 ∧ a2 = 0 := by
      have hc := hlin a2 (-a1) 0
        (by simp only [Int.neg_mul, Int.zero_mul, Int.add_zero]; rw [Int.mul_comm a2 a1]; omega)
        (by simp [hb12.1, hb12.2])
      exact ⟨by omega, hc.1⟩
    rw [ha12.1, hb12.1, hf0] at h1
    have hcontra := congrArg (fun g : Fin 2 → Int × Int => (g ⟨0, by decide⟩).1) h1
    simp [e1] at hcontra

end OMA.P_mo_44995

theorem OMA.solution : type_of% @OMA.S_mo_44995.main :=
  ⟨OMA.P_mo_44995.part1,
   OMA.P_mo_44995.part2,
   OMA.P_mo_44995.part3,
   OMA.P_mo_44995.part4,
   OMA.P_mo_44995.part5a,
   OMA.P_mo_44995.part5b⟩
