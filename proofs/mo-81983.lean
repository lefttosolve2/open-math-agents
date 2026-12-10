import OMAStatements.S_mo_81983
import Mathlib

-- Problem: mo-81983
-- Upstream: https://mathoverflow.net/questions/81983
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_81983
open OMA.S_mo_81983

def picSetoid (P : PicGroupoid) : Setoid P.Obj where
  r A B := Nonempty (P.Iso A B)
  iseqv := ⟨fun A => ⟨P.id A⟩, fun ⟨f⟩ => ⟨P.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨P.comp f g⟩⟩

def Q (P : PicGroupoid) : Type := Quotient (picSetoid P)

def toQ (P : PicGroupoid) (a : P.Obj) : Q P := Quotient.mk (picSetoid P) a

def addQ (P : PicGroupoid) : Q P → Q P → Q P :=
  Quotient.map₂ P.tensor (fun _ _ hab _ _ hcd => by
    obtain ⟨f⟩ := hab
    obtain ⟨g⟩ := hcd
    exact ⟨P.tensorIso f g⟩)

def negQ (P : PicGroupoid) : Q P → Q P :=
  Quotient.map P.dual (fun _ _ hab => by
    obtain ⟨f⟩ := hab
    exact ⟨P.dualIso f⟩)

theorem addQ_mk (P : PicGroupoid) (a b : P.Obj) :
    addQ P (toQ P a) (toQ P b) = toQ P (P.tensor a b) := rfl

theorem negQ_mk (P : PicGroupoid) (a : P.Obj) :
    negQ P (toQ P a) = toQ P (P.dual a) := rfl

theorem toQ_sound (P : PicGroupoid) {a b : P.Obj} (f : P.Iso a b) : toQ P a = toQ P b :=
  Quotient.sound ⟨f⟩

theorem toQ_exact (P : PicGroupoid) {a b : P.Obj} (h : toQ P a = toQ P b) :
    Nonempty (P.Iso a b) := Quotient.exact h

theorem Q_ind (P : PicGroupoid) {p : Q P → Prop} (h : ∀ a, p (toQ P a)) (x : Q P) : p x :=
  Quotient.inductionOn x h

instance qZero (P : PicGroupoid) : Zero (Q P) := ⟨toQ P P.unit⟩
instance qAdd (P : PicGroupoid) : Add (Q P) := ⟨addQ P⟩
instance qNeg (P : PicGroupoid) : Neg (Q P) := ⟨negQ P⟩

instance qGroup (P : PicGroupoid) : AddCommGroup (Q P) where
  add_assoc x y z := by
    induction x using Q_ind with | h a => ?_
    induction y using Q_ind with | h b => ?_
    induction z using Q_ind with | h c => ?_
    exact toQ_sound P (P.assoc a b c)
  zero_add x := by
    induction x using Q_ind with | h a => ?_
    exact toQ_sound P (P.unitL a)
  add_zero x := by
    induction x using Q_ind with | h a => ?_
    exact toQ_sound P (P.unitR a)
  add_comm x y := by
    induction x using Q_ind with | h a => ?_
    induction y using Q_ind with | h b => ?_
    exact toQ_sound P (P.braid a b)
  neg_add_cancel x := by
    induction x using Q_ind with | h a => ?_
    exact toQ_sound P (P.evalL a)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem toQ_tensor (P : PicGroupoid) (a b : P.Obj) :
    toQ P (P.tensor a b) = toQ P a + toQ P b := rfl

theorem toQ_dual (P : PicGroupoid) (a : P.Obj) :
    toQ P (P.dual a) = - toQ P a := rfl

theorem toQ_unit (P : PicGroupoid) : toQ P P.unit = 0 := rfl

theorem toQ_iterTensor (P : PicGroupoid) (n : Nat) (L : Fin n → P.Obj) :
    toQ P (iterTensor P n L) = ∑ i, toQ P (L i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, iterTensor, toQ_tensor, ih, add_comm]
    rfl

theorem toQ_altTensor (P : PicGroupoid) (n : Nat) (L : Fin n → P.Obj) :
    toQ P (altTensor P n L) = ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • toQ P (L i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, altTensor, toQ_tensor, ih]
    congr 1
    split_ifs with h
    · have : Even n := Nat.even_iff.mpr h
      rw [Fin.val_last, this.neg_one_pow, one_smul]
      rfl
    · have : Odd n := Nat.odd_iff.mpr (by omega)
      rw [Fin.val_last, this.neg_one_pow, toQ_dual, neg_one_smul]
      rfl

theorem det_tri_Q (D : DetSystem) {A B C : D.Obj} (h : D.Triangle A B C) :
    toQ D.P (D.det B) = toQ D.P (D.det A) + toQ D.P (D.det C) :=
  toQ_sound D.P (D.det_tri h)

theorem det_zero_Q (D : DetSystem) : toQ D.P (D.det D.zero) = 0 :=
  toQ_sound D.P D.det_zero

theorem toQ_iterOplus (D : DetSystem) (n : Nat) (gr : Fin n → D.Obj) :
    toQ D.P (D.det (iterOplus D n gr)) = ∑ i, toQ D.P (D.det (gr i)) := by
  induction n with
  | zero => exact det_zero_Q D
  | succ n ih =>
    rw [Fin.sum_univ_succ, iterOplus, det_tri_Q D (D.tri_oplus _ _), ih, add_comm]
    rfl

theorem toQ_filt (D : DetSystem) (n : Nat) : ∀ (K : D.Obj) (gr : Fin n → D.Obj)
    (_ : FinFiltration D K n gr), toQ D.P (D.det K) = ∑ i, toQ D.P (D.det (gr i)) := by
  induction n with
  | zero =>
    intro K gr F
    have h1 := F.F_zero
    have h2 := F.F_top
    rw [← h1, h2, det_zero_Q]
    rfl
  | succ n ih =>
    intro K gr F
    let F' : FinFiltration D (F.F ⟨1, by omega⟩) n (fun i => gr i.succ) :=
      { F := fun i => F.F i.succ
        F_zero := rfl
        F_top := F.F_top
        tri_step := fun i => by
          have := F.tri_step i.succ
          rw [← Fin.succ_castSucc] at this
          exact this }
    have h0 := F.tri_step 0
    have hK : toQ D.P (D.det K) = toQ D.P (D.det (F.F ⟨0, by omega⟩)) := by rw [F.F_zero]
    rw [Fin.sum_univ_succ, ← ih _ _ F', hK]
    exact (det_tri_Q D h0).trans (add_comm _ _)

theorem telescope {M : Type} [AddCommGroup M] (b : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • (b i + b (i + 1)) = b 0 - ((-1 : ℤ) ^ m) • b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_neg_one, neg_smul, smul_add]
    abel

end OMA.Aux_mo_81983

open OMA.S_mo_81983 OMA.Aux_mo_81983 Fin.CommRing in
theorem OMA.solution : type_of% @OMA.S_mo_81983.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D K n gr F
    have hK := toQ_filt D n K gr F
    refine ⟨toQ_exact D.P ?_, toQ_exact D.P ?_⟩
    · rw [hK, toQ_iterTensor]
    · rw [hK, toQ_iterOplus]
  · intro D n cd
    apply toQ_exact
    rw [toQ_altTensor, toQ_altTensor]
    let b : ℕ → Q D.P := fun i => if h : i < n + 1 then toQ D.P (D.det (cd.B ⟨i, h⟩)) else 0
    let hq : ℕ → Q D.P := fun i => if h : i < n then toQ D.P (D.det (cd.H ⟨i, h⟩)) else 0
    have hC : ∀ i : Fin n, toQ D.P (D.det (cd.C i)) = b i + hq i + b (i + 1) := by
      intro i
      rw [det_tri_Q D (cd.tri_CZB i), det_tri_Q D (cd.tri_BZH i)]
      simp only [b, hq, dif_pos i.isLt, dif_pos (Nat.lt_succ_of_lt i.isLt),
        dif_pos (Nat.succ_lt_succ i.isLt)]
      rfl
    have hH : ∀ i : Fin n, toQ D.P (D.det (cd.H i)) = hq i := by
      intro i
      simp only [hq, dif_pos i.isLt]
    simp only [hC, hH]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • hq i) n,
      Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • (b i + hq i + b (i + 1))) n]
    have e : ∀ i, ((-1 : ℤ) ^ i) • (b i + hq i + b (i + 1)) =
        ((-1 : ℤ) ^ i) • hq i + ((-1 : ℤ) ^ i) • (b i + b (i + 1)) := by
      intro i
      rw [← smul_add]
      congr 1
      abel
    simp only [e]
    rw [Finset.sum_add_distrib, telescope]
    have hb0 : b 0 = 0 := by
      simp only [b, dif_pos (Nat.succ_pos n)]
      rw [cd.B_zero, det_zero_Q]
    have hbn : b n = 0 := by
      simp only [b, dif_pos (Nat.lt_succ_self n)]
      rw [cd.B_top, det_zero_Q]
    rw [hb0, hbn, smul_zero, sub_zero, add_zero]
  · refine ⟨fun h => by have h' : (1 : Nat) = 2 := h; exact absurd h' (by decide),
      fun h => by have h' : (1 : Nat) = 2 := h; exact absurd h' (by decide), ⟨⟨(1 : Fin 5), ?_, by decide⟩⟩⟩
    rfl
  · refine ⟨fun A B => by simp only [det2F5, mul2F5]; ring, by decide, by decide, ?_⟩
    intro h
    have := congrArg Subtype.val h
    exact absurd this (by decide)
