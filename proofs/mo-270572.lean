import OMAStatements.S_mo_270572
import Mathlib

-- Problem: mo-270572
-- Upstream: https://mathoverflow.net/questions/270572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_270572
open OMA.S_mo_270572
open scoped BigOperators Matrix

lemma fs {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

abbrev Sq (n : Nat) := Matrix (Fin n) (Fin n) Int
abbrev J (r : Nat) : Sq (2*r) := sympJ r

lemma mm {n : Nat} (A B : Sq n) : matMul A B = A * B := by
  funext i j
  exact fs _

lemma mt {n : Nat} (A : Sq n) : matTrace A = Matrix.trace A := fs _

lemma sig (r : Nat) (A : Sq (2*r)) : sigma0 r A = -Aᵀ := rfl

lemma tau (r : Nat) (A : Sq (2*r)) : tau0 r A = J r * Aᵀ * J r := by
  calc
    _ = (show Sq (2*r) from matMul (J r) Aᵀ) * J r := mm _ _
    _ = _ := congrArg (fun X : Sq (2*r) => X * J r) (mm (J r) Aᵀ)

def sgn (r : Nat) (i : Fin (2*r)) : Int := if i.val < r then 1 else -1

lemma japply (r : Nat) (i j : Fin (2*r)) :
    J r i j = if j = i.rev then sgn r i else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hv := Fin.val_rev i
  simp only [J, sympJ, sgn, Fin.ext_iff]
  split_ifs <;> omega

lemma revsgn (r : Nat) (i : Fin (2*r)) : sgn r i.rev = -sgn r i := by
  have hi := i.isLt
  have hv := Fin.val_rev i
  simp only [sgn]
  split_ifs <;> omega

lemma jsquare (r : Nat) : J r * J r = -(1 : Sq (2*r)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [japply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Fin.rev_rev, revsgn, Matrix.neg_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [sgn]; split_ifs <;> decide
  · simp [h, Ne.symm h]

lemma jt (r : Nat) : (J r)ᵀ = -J r := by
  ext i j
  simp only [Matrix.transpose_apply, japply, Matrix.neg_apply]
  have h : i = j.rev ↔ j = i.rev := by
    constructor <;> intro h <;> rw [h, Fin.rev_rev]
  simp only [h]
  split_ifs with h
  · rw [h, revsgn]
  · simp

lemma br {n : Nat} (A B : Sq n) : matBracket A B = A * B - B * A := by
  exact congrArg₂ (fun X Y : Sq n => X - Y) (mm A B) (mm B A)

lemma sc {n : Nat} (c : Int) (A : Sq n) : matScale c A = c • A := rfl

lemma ss (r : Nat) (A : Sq (2*r)) : sigma0 r (sigma0 r A) = A := by
  simp [sig]; rfl

lemma tt (r : Nat) (A : Sq (2*r)) : tau0 r (tau0 r A) = A := by
  simp only [tau, Matrix.transpose_mul, jt, Matrix.transpose_transpose]
  simp [mul_assoc, ← mul_assoc (J r) (J r), jsquare]; rfl

lemma sb (r : Nat) (A B : Sq (2*r)) :
    sigma0 r (matBracket A B) = matBracket (sigma0 r A) (sigma0 r B) := by
  simp only [sig, br, Matrix.transpose_sub, Matrix.transpose_mul]
  noncomm_ring

lemma tb (r : Nat) (A B : Sq (2*r)) :
    tau0 r (matBracket A B) = matBracket (tau0 r A) (tau0 r B) := by
  simp only [tau, br, Matrix.transpose_sub, Matrix.transpose_mul]
  simp [mul_sub, sub_mul, mul_assoc, ← mul_assoc (J r) (J r), jsquare]
  abel

lemma st (r : Nat) (A : Sq (2*r)) : matTrace (sigma0 r A) = -matTrace A := by
  simp [sig, mt]

lemma trJ (r : Nat) (A : Sq (2*r)) : Matrix.trace (J r * A * J r) = - Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, jsquare]
  simp

lemma ttr (r : Nat) (A : Sq (2*r)) : matTrace (tau0 r A) = -matTrace A := by
  rw [tau, mt, trJ, Matrix.trace_transpose, mt]

lemma sf (r : Nat) (A B : Sq (2*r)) :
    matTrace (matMul (sigma0 r A) (sigma0 r B)) = matTrace (matMul A B) := by
  simp only [mm, mt, sig, neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose]
  exact Matrix.trace_mul_comm _ _

lemma tf (r : Nat) (A B : Sq (2*r)) :
    matTrace (matMul (tau0 r A) (tau0 r B)) = matTrace (matMul A B) := by
  simp only [mm, mt, tau]
  have h : J r * (A : Sq (2*r))ᵀ * J r * (J r * (B : Sq (2*r))ᵀ * J r) =
      -(J r * ((A : Sq (2*r))ᵀ * (B : Sq (2*r))ᵀ) * J r) := by
    simp [mul_assoc, ← mul_assoc (J r) (J r), jsquare]
  rw [h, Matrix.trace_neg, trJ, neg_neg, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm]


lemma sigscale (r : Nat) (c : Int) (A : Sq (2*r)) :
    sigma0 r (matScale c A) = matScale c (sigma0 r A) := by
  simp only [sig, sc, Matrix.transpose_smul, smul_neg]
  rfl

lemma tauscale (r : Nat) (c : Int) (A : Sq (2*r)) :
    tau0 r (matScale c A) = matScale c (tau0 r A) := by
  simp only [tau, sc, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

lemma scalesq {n : Nat} (k : Int) (A : Sq n) :
    matScale (paritySign k) (matScale (paritySign k) A) = A := by
  simp only [sc, paritySign]
  split_ifs <;> simp <;> rfl

lemma loopInv {n : Nat} (F : Mat n → Mat n)
    (hF : ∀ A, F (F A) = A) (hsc : ∀ c A, F (matScale c A) = matScale c (F A))
    (P : LaurentPoly n) :
    (P.map (fun term => (term.1, matScale (paritySign term.1) (F term.2)))).map
      (fun term => (term.1, matScale (paritySign term.1) (F term.2))) = P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, hsc, hF, ih]
    rw [show matScale (paritySign p.1) (matScale (paritySign p.1) p.2) = p.2 from scalesq _ _]

lemma traceScale {n : Nat} (a b : Int) (A B : Sq n) :
    matTrace (matMul (matScale a A) (matScale b B)) = a * b * matTrace (matMul A B) := by
  simp only [mm, mt, sc, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma signCancel (a b : Int) (h : a+b=0) : paritySign a * paritySign b = 1 := by
  unfold paritySign
  split_ifs <;> omega

lemma termInv {n : Nat} (F : Mat n → Mat n)
    (hF : ∀ A B, matTrace (matMul (F A) (F B)) = matTrace (matMul A B))
    (p : Int × Mat n) (Q : LaurentPoly n) :
    cocycleTerm (p.1, matScale (paritySign p.1) (F p.2))
      (Q.map (fun term => (term.1, matScale (paritySign term.1) (F term.2)))) = cocycleTerm p Q := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, cocycleTerm, ih]
    split_ifs with h
    · rw [show matTrace (matMul (matScale (paritySign p.1) (F p.2)) (matScale (paritySign q.1) (F q.2))) = _ from traceScale _ _ (F p.2) (F q.2), signCancel _ _ h, one_mul, hF]
    · rfl

lemma cocycleInv {n : Nat} (F : Mat n → Mat n)
    (hF : ∀ A B, matTrace (matMul (F A) (F B)) = matTrace (matMul A B))
    (P Q : LaurentPoly n) :
    affineCocycle (P.map (fun term => (term.1, matScale (paritySign term.1) (F term.2))))
      (Q.map (fun term => (term.1, matScale (paritySign term.1) (F term.2)))) =
      affineCocycle P Q := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, affineCocycle, termInv F hF, ih]

lemma partOne (r : Nat) :
      (∀ A : Mat (2 * r), sigma0 r (sigma0 r A) = A ∧ tau0 r (tau0 r A) = A) ∧
      (∀ A B : Mat (2 * r),
        sigma0 r (matBracket A B) = matBracket (sigma0 r A) (sigma0 r B) ∧
        tau0 r (matBracket A B) = matBracket (tau0 r A) (tau0 r B)) ∧
      (∀ A : Mat (2 * r), matTrace A = 0 →
        matTrace (sigma0 r A) = 0 ∧ matTrace (tau0 r A) = 0) ∧
      (∀ A B : Mat (2 * r),
        matTrace (matMul (sigma0 r A) (sigma0 r B)) = matTrace (matMul A B) ∧
        matTrace (matMul (tau0 r A) (tau0 r B)) = matTrace (matMul A B)) ∧
      (∀ P : LaurentPoly (2 * r),
        sigmaLoop r (sigmaLoop r P) = P ∧ tauLoop r (tauLoop r P) = P) ∧
      (∀ P Q : LaurentPoly (2 * r),
        affineCocycle (sigmaLoop r P) (sigmaLoop r Q) = affineCocycle P Q ∧
        affineCocycle (tauLoop r P) (tauLoop r Q) = affineCocycle P Q) := by
  refine ⟨fun A => ⟨ss r A, tt r A⟩, fun A B => ⟨sb r A B, tb r A B⟩, ?_,
    fun A B => ⟨sf r A B, tf r A B⟩, ?_, ?_⟩
  · intro A h
    exact ⟨by rw [show matTrace (sigma0 r A) = -matTrace A from st r A, h, neg_zero], by rw [show matTrace (tau0 r A) = -matTrace A from ttr r A, h, neg_zero]⟩
  · intro P
    exact ⟨loopInv _ (ss r) (sigscale r) P, loopInv _ (tt r) (tauscale r) P⟩
  · intro P Q
    exact ⟨cocycleInv _ (sf r) P Q, cocycleInv _ (tf r) P Q⟩


def delta {n : Nat} (k : Nat) (i : Fin n) : Int := if i.val = k then 1 else 0

def ev {n : Nat} (f : Fin n → Int) (k : Nat) : Int := if h : k < n then f ⟨k,h⟩ else 0

lemma sumDelta {n : Nat} (f : Fin n → Int) (k : Nat) :
    (∑ i, delta k i * f i) = ev f k := by
  unfold ev
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k,h⟩ : Fin n)]
    · simp [delta]
    · intro b _ hb
      have hn : b.val ≠ k := fun hh => hb (Fin.ext hh)
      simp [delta, hn]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    have hn : i.val ≠ k := by omega
    simp [delta, hn]

lemma rowMTau (r : Nat) (hr : 2 ≤ r) (i : Fin (r+1)) (k : Fin (2*r)) :
    corootEmbTau r i k =
    if i.val = 0 then 2 * delta 0 k + delta 1 k + delta (2*r-1) k
    else if i.val < r then delta i.val k + delta (2*r-i.val) k
    else delta r k := by
  have hi := i.isLt
  have hk := k.isLt
  simp only [corootEmbTau, delta]
  split_ifs <;> omega

lemma rowRTau (r : Nat) (j : Fin (r+1)) (l : Fin (2*r)) :
    rootResTau r j l = if j.val = 0 then delta 0 l + delta 1 l else delta j.val l := by
  simp only [rootResTau, delta]
  split_ifs <;> omega

lemma rowMSigma (r : Nat) (hr : 2 ≤ r) (i : Fin (r+1)) (k : Fin (2*r)) :
    corootEmbSigma r i k =
    if i.val = 0 then 2 * delta r k + delta (r-1) k + delta (r+1) k
    else if i.val < r then delta (r-i.val) k + delta (r+i.val) k
    else delta 0 k := by
  have hi := i.isLt
  have hk := k.isLt
  simp only [corootEmbSigma, delta]
  split_ifs <;> omega

lemma rowRSigma (r : Nat) (j : Fin (r+1)) (l : Fin (2*r)) :
    rootResSigma r j l =
    if j.val = 0 then delta r l + delta (r+1) l
    else if j.val < r then delta (r+j.val) l else delta 0 l := by
  simp only [rootResSigma, delta]
  split_ifs <;> omega

lemma mTauSum (r : Nat) (hr : 2 ≤ r) (i : Fin (r+1)) (f : Fin (2*r) → Int) :
    (∑ k, corootEmbTau r i k * f k) =
    if i.val = 0 then 2 * ev f 0 + ev f 1 + ev f (2*r-1)
    else if i.val < r then ev f i.val + ev f (2*r-i.val)
    else ev f r := by
  simp only [rowMTau r hr]
  split_ifs <;> simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sumDelta]

lemma mSigmaSum (r : Nat) (hr : 2 ≤ r) (i : Fin (r+1)) (f : Fin (2*r) → Int) :
    (∑ k, corootEmbSigma r i k * f k) =
    if i.val = 0 then 2 * ev f r + ev f (r-1) + ev f (r+1)
    else if i.val < r then ev f (r-i.val) + ev f (r+i.val)
    else ev f 0 := by
  simp only [rowMSigma r hr]
  split_ifs <;> simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sumDelta]

lemma rTauSum (r : Nat) (j : Fin (r+1)) (f : Fin (2*r) → Int) :
    (∑ l, f l * rootResTau r j l) =
    if j.val = 0 then ev f 0 + ev f 1 else ev f j.val := by
  simp only [mul_comm (f _), rowRTau]
  split_ifs <;> simp only [add_mul, Finset.sum_add_distrib, sumDelta]

lemma rSigmaSum (r : Nat) (j : Fin (r+1)) (f : Fin (2*r) → Int) :
    (∑ l, f l * rootResSigma r j l) =
    if j.val = 0 then ev f r + ev f (r+1)
    else if j.val < r then ev f (r+j.val) else ev f 0 := by
  simp only [mul_comm (f _), rowRSigma]
  split_ifs <;> simp only [add_mul, Finset.sum_add_distrib, sumDelta]

def adj (n a b : Nat) : Int :=
  if a = b then 2 else
  if a+1=b ∨ b+1=a ∨ (a=0 ∧ b+1=n) ∨ (b=0 ∧ a+1=n) then -1 else 0

lemma mod_next {n a : Nat} (ha : a < n) :
    (a+1)%n = if a+1=n then 0 else a+1 := by
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cartAdj (r : Nat) (i j : Fin (2*r)) :
    untwistedCartan r i j = adj (2*r) i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [untwistedCartan, adj, mod_next hi, mod_next hj]
  split_ifs <;> omega

lemma evAdj (r : Nat) (i : Fin (2*r)) (b : Nat) (hb : b < 2*r) :
    ev (untwistedCartan r i) b = adj (2*r) i.val b := by
  simp [ev, hb, cartAdj]

lemma ev_adj (n a b : Nat) (ha : a<n) :
    ev (fun i : Fin n => adj n i.val b) a = adj n a b := by
  simp [ev, ha]


def rtAdj (r j a : Nat) : Int :=
  if j=0 then adj (2*r) a 0 + adj (2*r) a 1 else adj (2*r) a j

def rsAdj (r j a : Nat) : Int :=
  if j=0 then adj (2*r) a r + adj (2*r) a (r+1)
  else if j<r then adj (2*r) a (r+j) else adj (2*r) a 0

lemma rtSumAdj (r : Nat) (hr : 2≤r) (j : Fin (r+1)) (k : Fin (2*r)) :
    (∑ l, untwistedCartan r k l * rootResTau r j l) = rtAdj r j.val k.val := by
  have hj := j.isLt
  rw [rTauSum]
  unfold rtAdj
  split_ifs <;> simp (disch := omega) only [evAdj]

lemma rsSumAdj (r : Nat) (hr : 2≤r) (j : Fin (r+1)) (k : Fin (2*r)) :
    (∑ l, untwistedCartan r k l * rootResSigma r j l) = rsAdj r j.val k.val := by
  have hj := j.isLt
  rw [rSigmaSum]
  unfold rsAdj
  split_ifs <;> simp (disch := omega) only [evAdj]

def ptN (r i j : Nat) : Int :=
  if i=0 then 2 * rtAdj r j 0 + rtAdj r j 1 + rtAdj r j (2*r-1)
  else if i<r then rtAdj r j i + rtAdj r j (2*r-i)
  else rtAdj r j r

def psN (r i j : Nat) : Int :=
  if i=0 then 2 * rsAdj r j r + rsAdj r j (r-1) + rsAdj r j (r+1)
  else if i<r then rsAdj r j (r-i) + rsAdj r j (r+i)
  else rsAdj r j 0

lemma evNat (n : Nat) (f : Nat → Int) (a : Nat) (ha : a<n) :
    ev (fun k : Fin n => f k.val) a = f a := by
  simp [ev, ha]

lemma ptEq (r : Nat) (hr : 2≤r) (i j : Fin (r+1)) :
    pairedCartan r (corootEmbTau r) (rootResTau r) i j = ptN r i.val j.val := by
  have hi := i.isLt
  simp only [pairedCartan, fs, rtSumAdj r hr, mTauSum r hr, ptN]
  split_ifs <;> simp (disch := omega) only [evNat]

lemma psEq (r : Nat) (hr : 2≤r) (i j : Fin (r+1)) :
    pairedCartan r (corootEmbSigma r) (rootResSigma r) i j = psN r i.val j.val := by
  have hi := i.isLt
  simp only [pairedCartan, fs, rsSumAdj r hr, mSigmaSum r hr, psN]
  split_ifs <;> simp (disch := omega) only [evNat]

def twN (r i j : Nat) : Int :=
    if i = j then 2
    else if r = 2 then
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then -2
      else if (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1
      else 0
    else
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then -1
      else if (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1
      else if i = r - 1 ∧ j = r then -2
      else if i = r ∧ j = r - 1 then -1
      else if 2 ≤ i ∧ i ≤ r - 1 ∧ 2 ≤ j ∧ j ≤ r - 1 ∧
          (i + 1 = j ∨ j + 1 = i) then -1
      else 0

lemma twEq (r : Nat) (i j : Fin (r+1)) : twistedCartan r i j = twN r i.val j.val := rfl

lemma pt00 (r : Nat) (hr : 3≤r) : ptN r 0 0 = twN r 0 0 := by
  simp (disch := omega) [ptN, rtAdj, adj, twN]
  split_ifs <;> omega

lemma pt0p (r b : Nat) (hr : 3≤r) (hb : 0<b ∧ b≤r) : ptN r 0 b = twN r 0 b := by
  simp (disch := omega) [ptN, rtAdj, adj, twN]
  split_ifs <;> omega

lemma adjPos (r a b : Nat) (ha : 0<a) (hb : 0<b) :
    adj (2*r) a b = if a=b then 2 else if a+1=b ∨ b+1=a then -1 else 0 := by
  unfold adj
  split_ifs <;> omega

lemma adja0 (r a : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) :
    adj (2*r) a 0 = if a=1 then -1 else 0 := by
  unfold adj
  split_ifs
  all_goals
    first
    | omega
    | simp only [true_and, false_or] at *
      all_goals omega

lemma adjopp0 (r a : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) :
    adj (2*r) (2*r-a) 0 = if a=1 then -1 else 0 := by
  unfold adj
  split_ifs
  all_goals
    first
    | omega
    | simp only [true_and, false_or] at *
      all_goals omega

lemma adja1 (r a : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) :
    adj (2*r) a 1 = if a=1 then 2 else if a=2 then -1 else 0 := by
  unfold adj
  split_ifs <;> omega

lemma adjopp1 (r a : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) :
    adj (2*r) (2*r-a) 1 = 0 := by
  unfold adj
  split_ifs
  all_goals
    first
    | omega
    | simp only [false_and, or_false] at *
      all_goals omega

lemma twa0 (r a : Nat) (hr : 3≤r) (ha : 0<a ∧ a≤r) :
    twN r a 0 = if a=2 then -1 else 0 := by
  unfold twN
  simp only [if_neg (show a ≠ 0 by omega), if_neg (show r ≠ 2 by omega)]
  split_ifs
  all_goals
    first
    | omega
    | simp only [and_true, and_false, false_or, or_false] at *
      all_goals omega

lemma ptm0 (r a : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) : ptN r a 0 = twN r a 0 := by
  simp only [ptN, rtAdj, if_neg (show a ≠ 0 by omega), if_pos ha.2, if_true,
    adja0 r a hr ha, adjopp0 r a hr ha, adja1 r a hr ha, adjopp1 r a hr ha, twa0 r a hr (by omega)]
  split_ifs <;> omega

lemma adjOppPos (r a b : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) (hb : 0<b ∧ b≤r) :
    adj (2*r) (2*r-a) b = if a=r-1 ∧ b=r then -1 else 0 := by
  unfold adj
  split_ifs <;> omega

lemma twInterior (r a b : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) (hb : 0<b ∧ b≤r) :
    twN r a b = if a=b then 2 else if a=r-1 ∧ b=r then -2 else if a+1=b ∨ b+1=a then -1 else 0 := by
  unfold twN
  simp only [if_neg (show r ≠ 2 by omega)]
  split_ifs <;> omega

lemma ptmp (r a b : Nat) (hr : 3≤r) (ha : 0<a ∧ a<r) (hb : 0<b ∧ b≤r) :
    ptN r a b = twN r a b := by
  simp only [ptN, rtAdj, if_neg (show a ≠ 0 by omega), if_pos ha.2, if_neg (show b ≠ 0 by omega),
    adjPos r a b ha.1 hb.1, adjOppPos r a b hr ha hb, twInterior r a b hr ha hb]
  split_ifs <;> omega

lemma adjr0 (r : Nat) (hr : 3≤r) : adj (2*r) r 0 = 0 := by
  unfold adj
  split_ifs
  all_goals
    first
    | omega
    | simp only [true_and, false_or] at *
      all_goals omega

lemma adjr1 (r : Nat) (hr : 3≤r) : adj (2*r) r 1 = 0 := by
  unfold adj
  split_ifs <;> omega

lemma ptl0 (r : Nat) (hr : 3≤r) : ptN r r 0 = twN r r 0 := by
  simp only [ptN, rtAdj, if_neg (show r ≠ 0 by omega), if_neg (Nat.lt_irrefl r), if_true,
    adjr0 r hr, adjr1 r hr, twa0 r r hr (by omega), if_neg (show r ≠ 2 by omega), add_zero]

lemma twLast (r b : Nat) (hr : 3≤r) (_hb : 0<b ∧ b≤r) :
    twN r r b = if r=b then 2 else if b=r-1 then -1 else 0 := by
  unfold twN
  simp only [if_neg (show r ≠ 2 by omega)]
  split_ifs
  all_goals
    first
    | omega
    | simp only [true_and] at *
      all_goals omega

lemma ptlp (r b : Nat) (hr : 3≤r) (hb : 0<b ∧ b≤r) : ptN r r b = twN r r b := by
  simp only [ptN, rtAdj, if_neg (show r ≠ 0 by omega), if_neg (Nat.lt_irrefl r),
    if_neg (show b ≠ 0 by omega), adjPos r r b (by omega) hb.1, twLast r b hr hb]
  split_ifs <;> omega

lemma pairTau (r : Nat) (hr : 2 ≤ r) (i j : Fin (r+1)) :
    pairedCartan r (corootEmbTau r) (rootResTau r) i j = twistedCartan r i j := by
  by_cases h2 : r=2
  · subst r; fin_cases i <;> fin_cases j <;> decide
  have hi := i.isLt
  have hj := j.isLt
  rw [ptEq r hr, twEq]
  by_cases hi0 : i.val=0
  · rw [hi0]
    by_cases hj0 : j.val=0
    · rw [hj0]; exact pt00 r (by omega)
    · exact pt0p r j.val (by omega) (by omega)
  by_cases him : i.val<r
  · by_cases hj0 : j.val=0
    · rw [hj0]; exact ptm0 r i.val (by omega) (by omega)
    · exact ptmp r i.val j.val (by omega) (by omega) (by omega)
  have hir : i.val=r := by omega
  rw [hir]
  by_cases hj0 : j.val=0
  · rw [hj0]; exact ptl0 r (by omega)
  · exact ptlp r j.val (by omega) (by omega)


def rot (r a : Nat) : Nat := if a<r then a+r else a-r

lemma rotAdj (r a b : Nat) (hr : 2≤r) (ha : a<2*r) (hb : b<2*r) :
    adj (2*r) (rot r a) (rot r b) = adj (2*r) a b := by
  unfold rot adj
  split_ifs <;> omega

lemma rotZero (r : Nat) (hr : 2≤r) : rot r 0 = r := by simp [rot, show 0<r by omega]
lemma rotOne (r : Nat) (hr : 2≤r) : rot r 1 = r+1 := by simp [rot, show 1<r by omega, Nat.add_comm]
lemma rotLast (r : Nat) (hr : 2≤r) : rot r (2*r-1) = r-1 := by
  simp [rot, show ¬ 2*r-1<r by omega]
  omega
lemma rotR (r : Nat) : rot r r = 0 := by simp [rot]
lemma rotMid (r a : Nat) (ha : a<r) : rot r a = r+a := by simp [rot, ha, Nat.add_comm]
lemma rotOpp (r a : Nat) (ha : a<r) : rot r (2*r-a) = r-a := by
  simp [rot, show ¬ 2*r-a<r by omega]
  omega

lemma rotRes (r j a : Nat) (hr : 2≤r) (hj : j≤r) (ha : a<2*r) :
    rsAdj r j (rot r a) = rtAdj r j a := by
  unfold rsAdj rtAdj
  by_cases h0 : j=0
  · simp only [if_pos h0]
    have hA := rotAdj r a 0 hr ha (by omega)
    have hB := rotAdj r a 1 hr ha (by omega)
    rw [rotZero r hr] at hA
    rw [rotOne r hr] at hB
    rw [hA, hB]
  · simp only [if_neg h0]
    by_cases hjr : j<r
    · have hA := rotAdj r a j hr ha (by omega)
      rw [rotMid r j hjr] at hA
      rw [if_pos hjr, hA]
    · have h : j=r := by omega
      subst j
      have hA := rotAdj r a r hr ha (by omega)
      rw [rotR r] at hA
      rw [if_neg (Nat.lt_irrefl _), hA]

lemma rotPair (r a b : Nat) (hr : 2≤r) (ha : a≤r) (hb : b≤r) :
    psN r a b = ptN r a b := by
  unfold psN ptN
  by_cases h0 : a=0
  · simp only [if_pos h0]
    have hA := rotRes r b 0 hr hb (by omega)
    have hB := rotRes r b (2*r-1) hr hb (by omega)
    have hC := rotRes r b 1 hr hb (by omega)
    rw [rotZero r hr] at hA
    rw [rotLast r hr] at hB
    rw [rotOne r hr] at hC
    rw [hA, hB, hC]
    ring
  · simp only [if_neg h0]
    by_cases har : a<r
    · have hA := rotRes r b (2*r-a) hr hb (by omega)
      have hB := rotRes r b a hr hb (by omega)
      rw [rotOpp r a har] at hA
      rw [rotMid r a har] at hB
      simp only [if_pos har, hA, hB]
      ring
    · have hA := rotRes r b r hr hb (by omega)
      rw [rotR r] at hA
      simp only [if_neg har, hA]

lemma pairSigma (r : Nat) (hr : 2 ≤ r) (i j : Fin (r+1)) :
    pairedCartan r (corootEmbSigma r) (rootResSigma r) i j = twistedCartan r i j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [psEq r hr, rotPair r i.val j.val hr (by omega) (by omega), ← ptEq r hr]
  exact pairTau r hr i j


def prev (n j : Nat) : Nat := if j=0 then n-1 else j-1
def next (n j : Nat) : Nat := if j+1=n then 0 else j+1

lemma colU (r : Nat) (hr : 2 ≤ r) (i j : Fin (2*r)) :
    untwistedCartan r i j =
    2 * delta j.val i - delta (prev (2*r) j.val) i - delta (next (2*r) j.val) i := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [cartAdj, adj, prev, next, delta]
  split_ifs <;> omega

lemma uSum (r : Nat) (hr : 2 ≤ r) (v : Fin (2*r) → Int) (j : Fin (2*r)) :
    finSum (fun i => v i * untwistedCartan r i j) =
    2 * v j - ev v (prev (2*r) j.val) - ev v (next (2*r) j.val) := by
  have hj := j.isLt
  simp only [colU r hr, fs, mul_comm (v _), sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sumDelta, ev, dif_pos hj]

lemma evAt {n : Nat} (v : Fin n → Int) (i : Fin n) : ev v i.val = v i := by
  simp [ev, i.isLt]

lemma uNullConst (r : Nat) (hr : 2 ≤ r) : IsLeftNull (untwistedCartan r) (untwistedCentral r) := by
  intro j
  have hj := j.isLt
  rw [uSum r hr]
  have hp : prev (2*r) j.val < 2*r := by unfold prev; split_ifs <;> omega
  have hn : next (2*r) j.val < 2*r := by unfold next; split_ifs <;> omega
  simp [untwistedCentral, ev, hp, hn]

lemma uNullUnique (r : Nat) (hr : 2 ≤ r) (v : Fin (2*r) → Int)
    (hv : IsLeftNull (untwistedCartan r) v) : ∀ j : Fin (2*r), v j = ev v 0 := by
  have hrec : ∀ k : Nat, 1 ≤ k → k+1 < 2*r →
      2 * ev v k - ev v (k-1) - ev v (k+1) = 0 := by
    intro k hk hk'
    have h := hv ⟨k, by omega⟩
    rw [uSum r hr] at h
    simp only [prev, next, if_neg (show k ≠ 0 by omega), if_neg (show k+1 ≠ 2*r by omega)] at h
    have he : ev v k = v ⟨k, by omega⟩ := by simp [ev, show k < 2*r by omega]
    rw [he]
    exact h
  have hseq : ∀ k : Nat, k < 2*r →
      ev v k = ev v 0 + (k : Int) * (ev v 1 - ev v 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h0 : k=0
      · subst k; simp
      by_cases h1 : k=1
      · subst k; ring
      have h := hrec (k-1) (by omega) (by omega)
      have h1' := ih (k-1) (by omega) (by omega)
      have h2' := ih (k-2) (by omega) (by omega)
      have ha : k-1+1=k := by omega
      have hb : k-1-1=k-2 := by omega
      rw [ha,hb,h1',h2'] at h
      push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega)] at h
      linarith
  have hz := hv ⟨0, by omega⟩
  rw [uSum r hr] at hz
  simp only [prev, next, if_true, zero_add, if_neg (show 1 ≠ 2*r by omega)] at hz
  have he0 : v ⟨0, by omega⟩ = ev v 0 := by simp [ev, show 0 < 2*r by omega]
  rw [he0, hseq (2*r-1) (by omega)] at hz
  have hr' : (0 : Int) < (2*r-1 : Nat) := by exact_mod_cast (show 0 < 2*r-1 by omega)
  have hdiff : ev v 1 - ev v 0 = 0 := by
    nlinarith
  intro j
  rw [← evAt v j, hseq j.val j.isLt, hdiff, mul_zero, add_zero]

def colTF (r j : Nat) (i : Fin (r+1)) : Int :=
  if j=0 ∨ j=1 then 2 * delta j i - delta 2 i
  else if j=2 then
    if r=2 then 2 * delta 2 i - 2 * delta 0 i - 2 * delta 1 i
    else 2 * delta 2 i - delta 0 i - delta 1 i - delta 3 i
  else if j=r then 2 * delta r i - 2 * delta (r-1) i
  else 2 * delta j i - delta (j-1) i - delta (j+1) i

lemma colT (r : Nat) (hr : 2 ≤ r) (i j : Fin (r+1)) :
    twistedCartan r i j = colTF r j.val i := by
  have hi := i.isLt
  have hj := j.isLt
  unfold twistedCartan colTF delta
  generalize hi' : i.val = a at *
  generalize hj' : j.val = b at *
  clear hi' hj' i j
  by_cases h2 : r=2
  · simp [h2]
    split_ifs <;> omega
  by_cases hb0 : b=0
  · subst b
    simp (disch := omega) [h2]
    split_ifs <;> omega
  by_cases hb1 : b=1
  · subst b
    simp (disch := omega) [h2]
    split_ifs <;> omega
  by_cases hb2 : b=2
  · subst b
    simp (disch := omega) [h2]
    split_ifs <;> omega
  by_cases hbr : b=r
  · subst b
    simp (disch := omega) [h2]
    split_ifs <;> omega
  · simp (disch := omega) [h2, hb0, hb1, hb2, hbr]
    split_ifs <;> omega

lemma tSum (r : Nat) (hr : 2 ≤ r) (w : Fin (r+1) → Int) (j : Fin (r+1)) :
    finSum (fun i => w i * twistedCartan r i j) =
    if j.val=0 ∨ j.val=1 then 2 * w j - ev w 2
    else if j.val=2 then
      if r=2 then 2 * ev w 2 - 2 * ev w 0 - 2 * ev w 1
      else 2 * ev w 2 - ev w 0 - ev w 1 - ev w 3
    else if j.val=r then 2 * ev w r - 2 * ev w (r-1)
    else 2 * w j - ev w (j.val-1) - ev w (j.val+1) := by
  simp only [fs, colT r hr, colTF]
  split_ifs <;> simp only [mul_comm (w _), sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sumDelta, evAt]

lemma labelEv (r k : Nat) (hk : k < r+1) :
    ev (kacCorootLabels r) k = if k<2 then 1 else 2 := by
  simp [ev, hk, kacCorootLabels]

lemma tNullConst (r : Nat) (hr : 2 ≤ r) : IsLeftNull (twistedCartan r) (kacCorootLabels r) := by
  intro j
  have hj := j.isLt
  rw [tSum r hr]
  split_ifs <;> simp (disch := omega) only [labelEv, kacCorootLabels] <;> split_ifs <;> omega

lemma tNullUnique (r : Nat) (hr : 2 ≤ r) (w : Fin (r+1) → Int)
    (hw : IsLeftNull (twistedCartan r) w) :
    ∀ i : Fin (r+1), w i = ev w 0 * kacCorootLabels r i := by
  have hbase : ∀ k : Nat, k ≤ 1 → 2 * ev w k = ev w 2 := by
    intro k hk
    have h := hw ⟨k, by omega⟩
    rw [tSum r hr] at h
    simp (disch := omega) only [if_pos (show k=0 ∨ k=1 by omega)] at h
    have he : ev w k = w ⟨k, by omega⟩ := by simp [ev, show k<r+1 by omega]
    rw [he]
    omega
  have h1 : ev w 1 = ev w 0 := by have := hbase 0 (by omega); have := hbase 1 (by omega); omega
  have h2 : ev w 2 = 2 * ev w 0 := by have := hbase 0 (by omega); omega
  have hseq : ∀ k : Nat, 2 ≤ k → k ≤ r → ev w k = 2 * ev w 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hkr
      by_cases he : k=2
      · subst k; exact h2
      by_cases he3 : k=3
      · subst k
        have hh := hw ⟨2, by omega⟩
        rw [tSum r hr] at hh
        simp (disch := omega) only [if_false, if_true, show ¬ (2=0 ∨ 2=1) by decide, show r≠2 by omega] at hh
        omega
      have hh := hw ⟨k-1, by omega⟩
      rw [tSum r hr] at hh
      simp (disch := omega) only [if_false, show ¬ (k-1=0 ∨ k-1=1) by omega,
        show k-1≠2 by omega, show k-1≠r by omega] at hh
      have hprev : w ⟨k-1, by omega⟩ = ev w (k-1) := by simp [ev, show k-1<r+1 by omega]
      rw [hprev, show k-1+1=k by omega, show k-1-1=k-2 by omega] at hh
      have hA := ih (k-1) (by omega) (by omega) (by omega)
      have hB := ih (k-2) (by omega) (by omega) (by omega)
      omega
  intro i
  have hi := i.isLt
  rw [← evAt w i]
  unfold kacCorootLabels
  split_ifs with h
  · have : i.val=0 ∨ i.val=1 := by omega
    rcases this with h0|h0 <;> rw [h0] <;> simp [h1]
  · rw [hseq i.val (by omega) (by omega)]
    ring


def colMT (r j : Nat) (i : Fin (r+1)) : Int :=
  if j=0 then 2 * delta 0 i
  else if j=1 ∨ j=2*r-1 then delta 0 i + delta 1 i
  else if j≤r then delta j i else delta (2*r-j) i

def colMS (r j : Nat) (i : Fin (r+1)) : Int :=
  if j=r then 2 * delta 0 i
  else if j=r-1 ∨ j=r+1 then delta 0 i + delta 1 i
  else if j=0 then delta r i
  else if j<r then delta (r-j) i else delta (j-r) i

lemma colMTau (r : Nat) (hr : 2 ≤ r) (i : Fin (r+1)) (j : Fin (2*r)) :
    corootEmbTau r i j = colMT r j.val i := by
  have hi := i.isLt
  have hj := j.isLt
  unfold corootEmbTau colMT delta
  generalize hi' : i.val = a at *
  generalize hj' : j.val = b at *
  clear hi' hj' i j
  by_cases h0 : b=0
  · subst b; simp (disch := omega); split_ifs <;> omega
  by_cases h1 : b=1 ∨ b=2*r-1
  · simp (disch := omega) [h0, h1]; split_ifs <;> omega
  by_cases h2 : b≤r
  · simp (disch := omega) [h0, h1, h2]; split_ifs <;> omega
  · simp (disch := omega) [h0, h1, h2]; split_ifs <;> omega

lemma colMSigma (r : Nat) (hr : 2 ≤ r) (i : Fin (r+1)) (j : Fin (2*r)) :
    corootEmbSigma r i j = colMS r j.val i := by
  have hi := i.isLt
  have hj := j.isLt
  unfold corootEmbSigma colMS delta
  generalize hi' : i.val = a at *
  generalize hj' : j.val = b at *
  clear hi' hj' i j
  by_cases h0 : b=r
  · subst b; simp (disch := omega); split_ifs <;> omega
  by_cases h1 : b=r-1 ∨ b=r+1
  · simp (disch := omega) [h0, h1]; split_ifs <;> omega
  by_cases h2 : b=0
  · subst b; simp (disch := omega) [h0]; split_ifs <;> omega
  by_cases h3 : b<r
  · simp (disch := omega) [h0,h1,h2,h3]; split_ifs <;> omega
  · simp (disch := omega) [h0,h1,h2,h3]; split_ifs <;> omega

lemma labelsAt (r k : Nat) (hk : k<r+1) :
    ev (kacCorootLabels r) k = if k<2 then 1 else 2 := by
  simp [ev, hk, kacCorootLabels]

lemma cTau (r : Nat) (hr : 2 ≤ r) (j : Fin (2*r)) :
    embeddedCentral r (corootEmbTau r) j = 2 * untwistedCentral r j := by
  have hj := j.isLt
  simp only [embeddedCentral, fs, colMTau r hr, colMT, untwistedCentral]
  split_ifs <;> simp (disch := omega) only [mul_comm (kacCorootLabels r _), add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, sumDelta, labelsAt, if_pos, if_neg] <;> omega

lemma cSigma (r : Nat) (hr : 2 ≤ r) (j : Fin (2*r)) :
    embeddedCentral r (corootEmbSigma r) j = 2 * untwistedCentral r j := by
  have hj := j.isLt
  simp only [embeddedCentral, fs, colMSigma r hr, colMS, untwistedCentral]
  split_ifs <;> simp (disch := omega) only [mul_comm (kacCorootLabels r _), add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, sumDelta, labelsAt, if_pos, if_neg] <;> omega

lemma witness : ∃ X : Mat 4, matTrace X = 0 ∧ sigma0 2 X = X ∧ tau0 2 X ≠ X := by
  let X : Mat 4 := fun i j => if i.val=0 ∧ j.val=1 then 1 else if i.val=1 ∧ j.val=0 then -1 else 0
  refine ⟨X, ?_, ?_, ?_⟩
  · decide
  · funext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have hh := congrFun (congrFun h (0 : Fin 4)) (1 : Fin 4)
    exact (by decide : tau0 2 X 0 1 ≠ X 0 1) hh


end OMA.Aux_mo_270572

open OMA.S_mo_270572 OMA.Aux_mo_270572 in
theorem OMA.solution : type_of% @OMA.S_mo_270572.main := by
  refine ⟨fun r _ => partOne r, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨pairTau r hr, pairSigma r hr⟩
  · intro r hr
    refine ⟨uNullConst r hr, ?_, tNullConst r hr, ?_, fun j => ⟨cTau r hr j, cSigma r hr j⟩⟩
    · intro v hv j
      exact (uNullUnique r hr v hv j).trans (by simp [ev, show 0 < 2*r by omega])
    · intro w hw i
      exact (tNullUnique r hr w hw i).trans (by simp [ev])
  · refine ⟨witness, ?_, ?_, ?_⟩
    · funext j
      exact (cSigma 2 (by decide) j).trans (cTau 2 (by decide) j).symm
    · intro h
      have hh := congrFun h (0 : Fin 4)
      exact (by decide : embeddedCentral 2 (corootEmbSigma 2) 0 ≠ untwistedCentral 2 0) hh
    · intro h
      have hh := congrFun h (0 : Fin 4)
      exact (by decide : embeddedCentral 2 (corootEmbTau 2) 0 ≠ 0) hh
