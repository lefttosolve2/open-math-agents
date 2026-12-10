import OMAStatements.S_mo_314172
import Mathlib

-- Problem: mo-314172
-- Upstream: https://mathoverflow.net/questions/314172
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_314172
open OMA.S_mo_314172

theorem sumFinInt_eq (n : Nat) (f : Fin n → Int) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl

theorem matMul_eq {n : Nat} (A B : Fin n → Fin n → Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [matMul, sumFinInt_eq, Matrix.mul_apply]

theorem matId_eq (n : Nat) : Matrix.of (matId n) = 1 := by
  ext i j
  simp [matId, Matrix.one_apply]

theorem matTrace_eq (n : Nat) (A : Fin n → Fin n → Int) :
    matTrace n A = Matrix.trace (Matrix.of A) := by
  simp [matTrace, sumFinInt_eq, Matrix.trace]

theorem iso_inv (M N : FinMat) (h : FinMatIso M N) :
    M.rank = N.rank ∧ matTrace M.rank M.mat = matTrace N.rank N.mat := by
  obtain ⟨m, A⟩ := M
  obtain ⟨n, B⟩ := N
  obtain ⟨hmn, P, Q, hPQ, hQP, hconj⟩ := h
  simp only at hmn
  subst hmn
  refine ⟨rfl, ?_⟩
  have e1 : Matrix.of P * Matrix.of A = Matrix.of B * Matrix.of P := by
    rw [← matMul_eq, ← matMul_eq]
    exact congrArg Matrix.of hconj
  have e2 : Matrix.of P * Matrix.of Q = 1 := by rw [← matMul_eq, hPQ, matId_eq]
  have e3 : Matrix.of Q * Matrix.of P = 1 := by rw [← matMul_eq, hQP, matId_eq]
  simp only [matTrace_eq]
  calc Matrix.trace (Matrix.of A) = Matrix.trace (Matrix.of Q * Matrix.of P * Matrix.of A) := by
        rw [e3, one_mul]
    _ = Matrix.trace (Matrix.of Q * (Matrix.of B * Matrix.of P)) := by rw [mul_assoc, e1]
    _ = Matrix.trace ((Matrix.of B * Matrix.of P) * Matrix.of Q) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Matrix.of B) := by rw [mul_assoc, e2, mul_one]

theorem block_trace {n m : Nat} (A : Fin n → Fin n → Int) (U : Fin n → Fin m → Int)
    (C : Fin m → Fin m → Int) :
    matTrace (n + m) (matBlockTri A U C) = matTrace n A + matTrace m C := by
  simp only [matTrace, sumFinInt_eq]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [matBlockTri]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [matBlockTri]

theorem cofiber_inv (M E N : FinMat) (h : FinMatCofiber M E N) :
    E.rank = M.rank + N.rank ∧ matTrace E.rank E.mat = matTrace M.rank M.mat + matTrace N.rank N.mat := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨h1, h2⟩ := iso_inv _ _ hU
  refine ⟨h1, ?_⟩
  rw [h2]
  exact block_trace _ _ _

def AuxInv (f : Nat → AutoCW → Int) : Prop :=
  (∀ k X Y, AutoCWIso X Y → f k X = f k Y) ∧
  (∀ k X Y, f k (autoCWAdd X Y) = f k X + f k Y) ∧
  (∀ k A B C, AutoCWCofiber A B C → f k B = f k A + f k C)

theorem euler_inv : AuxInv eulerCharAux := by
  refine ⟨?_, ?_, ?_⟩
  · intro k X
    induction X generalizing k with
    | nil => intro Y h; cases Y with
      | nil => rfl
      | cons N Ys => simp [AutoCWIso] at h
    | cons M Xs ih => intro Y h; cases Y with
      | nil => simp [AutoCWIso] at h
      | cons N Ys =>
        simp only [AutoCWIso] at h
        simp only [eulerCharAux, (iso_inv _ _ h.1).1, ih (k + 1) Ys h.2]
  · intro k X
    induction X generalizing k with
    | nil => intro Y; simp [autoCWAdd, eulerCharAux]
    | cons M Xs ih => intro Y; cases Y with
      | nil => simp [autoCWAdd, eulerCharAux]
      | cons N Ys =>
        simp only [autoCWAdd, eulerCharAux, ih, finMatAdd, Int.ofNat_eq_natCast]
        push_cast
        ring
  · intro k A
    induction A generalizing k with
    | nil => intro B C h; cases B with
      | nil => cases C with
        | nil => simp [eulerCharAux]
        | cons _ _ => simp [AutoCWCofiber] at h
      | cons _ _ => cases C <;> simp [AutoCWCofiber] at h
    | cons M As ih => intro B C h; cases B with
      | nil => cases C <;> simp [AutoCWCofiber] at h
      | cons E Bs => cases C with
        | nil => simp [AutoCWCofiber] at h
        | cons N Cs =>
          simp only [AutoCWCofiber] at h
          simp only [eulerCharAux, (cofiber_inv _ _ _ h.1).1, ih (k + 1) Bs Cs h.2,
            Int.ofNat_eq_natCast]
          push_cast
          ring

theorem lef_inv : AuxInv lefschetzAux := by
  refine ⟨?_, ?_, ?_⟩
  · intro k X
    induction X generalizing k with
    | nil => intro Y h; cases Y with
      | nil => rfl
      | cons N Ys => simp [AutoCWIso] at h
    | cons M Xs ih => intro Y h; cases Y with
      | nil => simp [AutoCWIso] at h
      | cons N Ys =>
        simp only [AutoCWIso] at h
        simp only [lefschetzAux, (iso_inv _ _ h.1).2, ih (k + 1) Ys h.2]
  · intro k X
    induction X generalizing k with
    | nil => intro Y; simp [autoCWAdd, lefschetzAux]
    | cons M Xs ih => intro Y; cases Y with
      | nil => simp [autoCWAdd, lefschetzAux]
      | cons N Ys =>
        simp only [autoCWAdd, lefschetzAux, ih, finMatAdd, matBlockDiag, block_trace]
        ring
  · intro k A
    induction A generalizing k with
    | nil => intro B C h; cases B with
      | nil => cases C with
        | nil => simp [lefschetzAux]
        | cons _ _ => simp [AutoCWCofiber] at h
      | cons _ _ => cases C <;> simp [AutoCWCofiber] at h
    | cons M As ih => intro B C h; cases B with
      | nil => cases C <;> simp [AutoCWCofiber] at h
      | cons E Bs => cases C with
        | nil => simp [AutoCWCofiber] at h
        | cons N Cs =>
          simp only [AutoCWCofiber] at h
          simp only [lefschetzAux, (cofiber_inv _ _ _ h.1).2, ih (k + 1) Bs Cs h.2]
          ring

def valL (f : AutoCW → Int) (l : List (Bool × AutoCW)) : Int :=
  (l.map (fun p => if p.1 then f p.2 else - f p.2)).sum

theorem valL_append (f : AutoCW → Int) (a b : List (Bool × AutoCW)) :
    valL f (a ++ b) = valL f a + valL f b := by
  simp [valL, List.map_append, List.sum_append]

theorem valL_resp (g : Nat → AutoCW → Int) (hg : AuxInv g) (a b : List (Bool × AutoCW))
    (h : K0Rel a b) : valL (g 0) a = valL (g 0) b := by
  obtain ⟨hi, hc, hf⟩ := hg
  induction h with
  | cancel_tf X => simp [valL]
  | cancel_ft X => simp [valL]
  | comm a b => rw [valL_append, valL_append, add_comm]
  | congr_left c a b _ ih => rw [valL_append, valL_append, ih]
  | congr_right a b c _ ih => rw [valL_append, valL_append, ih]
  | iso X Y hXY => simp [valL, hi 0 X Y hXY]
  | coprod X Y => simp [valL, hc 0 X Y]
  | cofiber A B C hABC => simp [valL, hf 0 A B C hABC]

def evK (g : Nat → AutoCW → Int) (hg : AuxInv g) : K0AutoCW → Int :=
  Quot.lift (valL (g 0)) (valL_resp g hg)

def addK : K0AutoCW → K0AutoCW → K0AutoCW :=
  Quot.map₂ (· ++ ·) (fun c a b h => K0Rel.congr_left c a b h)
    (fun a b c h => K0Rel.congr_right a b c h)

def repL (n : Nat) (l : List (Bool × AutoCW)) : List (Bool × AutoCW) :=
  (List.replicate n l).flatten

def mulL (k : Int) (X : AutoCW) : List (Bool × AutoCW) :=
  if 0 ≤ k then repL k.toNat [(true, X)] else repL (-k).toNat [(false, X)]

theorem valL_rep (f : AutoCW → Int) (n : Nat) (l : List (Bool × AutoCW)) :
    valL f (repL n l) = n * valL f l := by
  induction n with
  | zero => simp [repL, valL]
  | succ n ih =>
    have : repL (n + 1) l = l ++ repL n l := by simp [repL, List.replicate_succ]
    rw [this, valL_append, ih]
    push_cast
    ring

theorem valL_mul (f : AutoCW → Int) (k : Int) (X : AutoCW) :
    valL f (mulL k X) = k * f X := by
  unfold mulL
  split_ifs with h
  · rw [valL_rep]
    simp [valL, Int.toNat_of_nonneg h]
  · rw [valL_rep, Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega)]
    simp [valL]

theorem phi_rep (φ : K0AutoCW → Int) (hφ : ∀ a b, φ (addK a b) = φ a + φ b) (n : Nat)
    (l : List (Bool × AutoCW)) :
    φ (Quot.mk K0Rel (repL n l)) = n * φ (Quot.mk K0Rel l) := by
  have hz : φ (Quot.mk K0Rel []) = 0 := by
    have := hφ (Quot.mk K0Rel []) (Quot.mk K0Rel [])
    have e : addK (Quot.mk K0Rel []) (Quot.mk K0Rel []) = Quot.mk K0Rel [] := rfl
    rw [e] at this
    omega
  induction n with
  | zero => simp [repL, hz]
  | succ n ih =>
    have : repL (n + 1) l = l ++ repL n l := by simp [repL, List.replicate_succ]
    have e : Quot.mk K0Rel (l ++ repL n l) = addK (Quot.mk K0Rel l) (Quot.mk K0Rel (repL n l)) :=
      rfl
    rw [this, e]
    refine (hφ _ _).trans ?_
    rw [ih]
    push_cast
    ring

theorem phi_mul (φ : K0AutoCW → Int) (hφ : ∀ a b, φ (addK a b) = φ a + φ b) (k : Int)
    (X : AutoCW) : φ (Quot.mk K0Rel (mulL k X)) = k * φ (k0Class X) := by
  have hz : φ (Quot.mk K0Rel []) = 0 := by
    have := hφ (Quot.mk K0Rel []) (Quot.mk K0Rel [])
    have e : addK (Quot.mk K0Rel []) (Quot.mk K0Rel []) = Quot.mk K0Rel [] := rfl
    rw [e] at this
    omega
  have hneg : φ (Quot.mk K0Rel [(false, X)]) = - φ (k0Class X) := by
    have := hφ (k0Class X) (Quot.mk K0Rel [(false, X)])
    have e : addK (k0Class X) (Quot.mk K0Rel [(false, X)]) = Quot.mk K0Rel [] :=
      Quot.sound (K0Rel.cancel_tf X)
    rw [e, hz] at this
    omega
  unfold mulL
  split_ifs with h
  · rw [phi_rep φ hφ, Int.toNat_of_nonneg h]
    rfl
  · rw [phi_rep φ hφ, Int.toNat_of_nonneg (by omega), hneg]
    ring

end OMA.Aux_mo_314172

open OMA.S_mo_314172 OMA.Aux_mo_314172 in
theorem OMA.solution : type_of% @OMA.S_mo_314172.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro M hM
    simp only [cwPt, List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hM
    exact ⟨matId 1, by funext i j; revert i j; decide, by funext i j; revert i j; decide⟩
  · intro M hM
    simp only [cwTwoId, List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hM
    exact ⟨matId 2, by funext i j; revert i j; decide, by funext i j; revert i j; decide⟩
  · intro M hM
    simp only [cwTwoSwap, List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hM
    exact ⟨swapMat2, by funext i j; revert i j; decide, by funext i j; revert i j; decide⟩
  · funext i j; revert i j; decide
  · refine ⟨evK eulerCharAux euler_inv, evK lefschetzAux lef_inv, addK, fun x y => rfl,
      fun X => ?_, fun X => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show valL (eulerCharAux 0) [(true, X)] = eulerChar X
      simp [valL, eulerChar]
    · show valL (lefschetzAux 0) [(true, X)] = lefschetzNum X
      simp [valL, lefschetzNum]
    · intro a b
      induction a using Quot.ind
      induction b using Quot.ind
      exact valL_append _ _ _
    · intro a b
      induction a using Quot.ind
      induction b using Quot.ind
      exact valL_append _ _ _
    · decide
    · intro h
      have := congrArg (evK lefschetzAux lef_inv) h
      exact absurd this (by decide)
    · intro h
      have h1 := h (k0Class cwTwoId) (k0Class cwTwoSwap) (by decide)
      have := congrArg (evK lefschetzAux lef_inv) h1
      exact absurd this (by decide)
    · rintro ⟨φ, hφ, hinj⟩
      let x := k0Class cwPt
      let p := φ (k0Class cwPt)
      let q := φ (k0Class cwTwoSwap)
      let w := mulL q cwPt ++ mulL (-p) cwTwoSwap
      have hz : φ (Quot.mk K0Rel []) = 0 := by
        have := hφ (Quot.mk K0Rel []) (Quot.mk K0Rel [])
        have e : addK (Quot.mk K0Rel []) (Quot.mk K0Rel []) = Quot.mk K0Rel [] := rfl
        rw [e] at this
        omega
      have hw : φ (Quot.mk K0Rel w) = φ (Quot.mk K0Rel []) := by
        have e : Quot.mk K0Rel w = addK (Quot.mk K0Rel (mulL q cwPt))
            (Quot.mk K0Rel (mulL (-p) cwTwoSwap)) := rfl
        rw [e]
        refine (hφ _ _).trans ?_
        rw [phi_mul φ hφ, phi_mul φ hφ, hz]
        ring
      have hw0 := hinj _ _ hw
      have hL := congrArg (evK lefschetzAux lef_inv) hw0
      have hE := congrArg (evK eulerCharAux euler_inv) hw0
      change valL (lefschetzAux 0) w = valL (lefschetzAux 0) [] at hL
      change valL (eulerCharAux 0) w = valL (eulerCharAux 0) [] at hE
      simp only [w, valL_append, valL_mul] at hL hE
      have v1 : lefschetzAux 0 cwPt = 1 := by decide
      have v2 : lefschetzAux 0 cwTwoSwap = 0 := by decide
      have v3 : eulerCharAux 0 cwPt = 1 := by decide
      have v4 : eulerCharAux 0 cwTwoSwap = 2 := by decide
      rw [v1, v2] at hL
      rw [v3, v4] at hE
      have hq : q = 0 := by simp [valL] at hL; linarith
      have hp : p = 0 := by simp [valL] at hE; linarith
      have hx : φ x = φ (Quot.mk K0Rel []) := by rw [hz]; exact hp
      have hx0 := hinj _ _ hx
      have := congrArg (evK eulerCharAux euler_inv) hx0
      exact absurd this (by decide)
  · intro n le hrefl hord
    let T : Matrix (Fin n) (Fin n) ℤ := fun j i => if le i j = true then 1 else 0
    have hT : ∀ c, posetIncidenceEval n le c = T.mulVec c := by
      intro c
      funext j
      simp only [posetIncidenceEval, sumFinInt_eq, Matrix.mulVec, dotProduct, T]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hdet : T.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · simp [T, hrefl]
      · intro i j hij
        simp only [T]
        have hij' : i < j := hij
        split_ifs with h
        · have := hord j i h
          exact absurd hij' (by rw [Fin.lt_def]; omega)
        · rfl
    have hU : IsUnit T.det := by rw [hdet]; exact isUnit_one
    refine ⟨fun c1 c2 h => ?_, fun v => ⟨T⁻¹.mulVec v, ?_⟩⟩
    · rw [hT, hT] at h
      have := congrArg (fun u => T⁻¹.mulVec u) h
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hU, Matrix.one_mulVec] at this
      exact this
    · rw [hT, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hU, Matrix.one_mulVec]
