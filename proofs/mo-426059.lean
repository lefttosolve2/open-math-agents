import OMAStatements.S_mo_426059
import Mathlib

-- Problem: mo-426059
-- Upstream: https://mathoverflow.net/questions/426059
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H_mo_426059
open OMA.S_mo_426059

section
variable (K : IDomain)

theorem add_zero' (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem add_neg' (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm]; exact K.add_left_neg a

theorem add_left_cancel' {a b c : K.carrier} (h : K.add a b = K.add a c) : b = c := by
  have h2 : K.add (K.neg a) (K.add a b) = K.add (K.neg a) (K.add a c) := by rw [h]
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h2
  exact h2

theorem mul_zero' (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.mul a (K.add K.zero K.zero) = K.add (K.mul a K.zero) (K.mul a K.zero) :=
    K.left_distrib _ _ _
  rw [K.zero_add] at h
  have h2 : K.add (K.mul a K.zero) K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [add_zero']; exact h
  exact (add_left_cancel' K h2).symm

theorem zero_mul' (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact mul_zero' K a

theorem mul_one' (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

theorem right_distrib' (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem neg_zero' : K.neg K.zero = K.zero := by
  have := K.add_left_neg K.zero
  rw [add_zero'] at this
  exact this

theorem neg_eq_zero' {a : K.carrier} (h : K.neg a = K.zero) : a = K.zero := by
  have := K.add_left_neg a
  rw [h, K.zero_add] at this
  exact this

theorem mul_ne_zero' {a b : K.carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  rcases K.mul_eq_zero a b h with h | h
  · exact ha h
  · exact hb h

theorem add4' (a b c d : K.carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc a c]

theorem sum_zero : ∀ (n : Nat) (f : Fin n → K.carrier), (∀ i, f i = K.zero) →
    domSumFin K n f = K.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    simp only [domSumFin]
    rw [sum_zero n _ (fun i => h _), h, K.zero_add]

theorem sum_single : ∀ (n : Nat) (f : Fin n → K.carrier) (i0 : Nat) (hi : i0 < n),
    (∀ i : Fin n, i.val ≠ i0 → f i = K.zero) → domSumFin K n f = f ⟨i0, hi⟩
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, i0, hi, h => by
    simp only [domSumFin]
    by_cases hn : i0 = n
    · subst hn
      rw [sum_zero K i0 _ (fun i => h _ (Nat.ne_of_lt i.isLt)), K.zero_add]
    · rw [sum_single n _ i0 (by omega) (fun i hi' => h _ hi'),
        h ⟨n, Nat.lt_succ_self n⟩ (fun e => hn e.symm), add_zero']

theorem sum_add : ∀ (n : Nat) (f g : Fin n → K.carrier),
    domSumFin K n (fun i => K.add (f i) (g i)) = K.add (domSumFin K n f) (domSumFin K n g)
  | 0, _, _ => by simp only [domSumFin]; rw [K.zero_add]
  | n + 1, f, g => by
    simp only [domSumFin]
    rw [sum_add n, add4']

theorem psMul_ord (p q : PS1 K) (a b : Nat) (hp : HasOrderGe K p a) (hq : HasOrderGe K q b)
    (r : Nat) (hr : r < a + b) : psMul K p q r = K.zero := by
  unfold psMul
  apply sum_zero K
  intro j
  have hj := j.isLt
  by_cases h : j.val < a
  · rw [hp _ h, zero_mul']
  · rw [hq _ (by omega), mul_zero']

theorem psMul_ord' (p q : PS1 K) (a b : Nat) (hp : HasOrderGe K p a) (hq : HasOrderGe K q b) :
    HasOrderGe K (psMul K p q) (a + b) := psMul_ord K p q a b hp hq

theorem psMul_lead (p q : PS1 K) (a b : Nat) (hp : HasOrderGe K p a) (hq : HasOrderGe K q b) :
    psMul K p q (a + b) = K.mul (p a) (q b) := by
  unfold psMul
  rw [sum_single K _ _ a (by omega)]
  · simp only [Nat.add_sub_cancel_left]
  · intro j hj
    have hj2 := j.isLt
    by_cases h : j.val < a
    · rw [hp _ h, zero_mul']
    · rw [hq _ (by omega), mul_zero']

theorem ord_zero (p : PS1 K) : HasOrderGe K p 0 := fun _ h => absurd h (Nat.not_lt_zero _)

def tx (m : Nat) (p : TruncPoly K m) : PS1 K :=
  fun r => if h : r < m then p ⟨r, h⟩ else K.zero

def tpow (m : Nat) (p : TruncPoly K m) : Nat → TruncPoly K m
  | 0 => truncOne K m
  | k + 1 => truncMul K m (tpow m p k) p

theorem tx_mul (m : Nat) (p q : TruncPoly K m) (r : Nat) (hr : r < m) :
    truncMul K m p q ⟨r, hr⟩ = psMul K (tx K m p) (tx K m q) r := by
  show domSumFin K (r + 1) _ = domSumFin K (r + 1) _
  apply congrArg
  funext j
  have hj := j.isLt
  unfold tx
  rw [dif_pos (show j.val < m by omega), dif_pos (show r - j.val < m by omega)]

theorem tx_of (m : Nat) (p : TruncPoly K m) (r : Nat) (hr : r < m) : tx K m p r = p ⟨r, hr⟩ :=
  dif_pos hr

theorem tpow_ord (m : Nat) (p : TruncPoly K m) (hp : HasOrderGe K (tx K m p) 1) :
    ∀ k, HasOrderGe K (tx K m (tpow K m p k)) k
  | 0 => ord_zero K _
  | k + 1 => by
    intro r hr
    by_cases h : r < m
    · rw [tx_of K m _ r h]
      exact (tx_mul K m _ _ r h).trans (psMul_ord K _ _ k 1 (tpow_ord m p hp k) hp r hr)
    · unfold tx
      rw [dif_neg h]

theorem tpow_lead (m : Nat) (p : TruncPoly K m) (hp : HasOrderGe K (tx K m p) 1)
    (hp1 : tx K m p 1 = K.one) : ∀ k, k < m → tx K m (tpow K m p k) k = K.one
  | 0, h => by
    rw [tx_of K m _ 0 h]
    rfl
  | k + 1, h => by
    rw [tx_of K m _ _ h]
    refine (tx_mul K m _ _ _ h).trans ?_
    rw [psMul_lead K _ _ k 1 (tpow_ord K m p hp k) hp, tpow_lead m p hp hp1 k (by omega), hp1,
      K.one_mul]

theorem tpow_const (m : Nat) (hm : 0 < m) (p : TruncPoly K m) (hp : tx K m p 0 ≠ K.zero) :
    ∀ k, tx K m (tpow K m p k) 0 ≠ K.zero
  | 0 => by
    rw [tx_of K m _ 0 hm]
    exact K.one_ne_zero
  | k + 1 => by
    rw [tx_of K m _ 0 hm]
    refine fun e => ?_
    have e2 : psMul K (tx K m (tpow K m p k)) (tx K m p) 0 = K.zero :=
      (tx_mul K m (tpow K m p k) p 0 hm).symm.trans e
    have e3 := (psMul_lead K _ _ 0 0 (ord_zero K (tx K m (tpow K m p k)))
      (ord_zero K (tx K m p))).symm.trans e2
    exact mul_ne_zero' K (tpow_const m hm p hp k) hp e3

theorem hom_tpow {n m : Nat} (φ : TruncAlgHom K n m) (p : TruncPoly K n) :
    ∀ k, φ.toFun (tpow K n p k) = tpow K m (φ.toFun p) k
  | 0 => φ.map_one
  | k + 1 => by
    show φ.toFun (truncMul K n _ _) = truncMul K m _ _
    rw [φ.map_mul, hom_tpow φ p k]

theorem part1 (d m : Nat) :
    (∃ φ : TruncAlgHom K (d + 1) m, ∀ y : TruncPoly K m, ∃ x : TruncPoly K (d + 1),
      φ.toFun x = y) ↔ m ≤ d + 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine Nat.le_of_not_lt (fun hlt => ?_)
    have hm : d + 1 < m := hlt
    let e1 : TruncPoly K m := fun i => if i.val = 1 then K.one else K.zero
    obtain ⟨x, hx⟩ := hφ e1
    let c := x ⟨0, Nat.succ_pos d⟩
    let n : TruncPoly K (d + 1) := truncAdd K _ x (truncSmul K _ (K.neg c) (truncOne K _))
    let y : TruncPoly K m := truncAdd K _ e1 (truncSmul K _ (K.neg c) (truncOne K _))
    have hy : φ.toFun n = y := by
      show φ.toFun (truncAdd K _ _ _) = _
      rw [φ.map_add, φ.map_smul, φ.map_one, hx]
    have hn : HasOrderGe K (tx K _ n) 1 := by
      intro r hr
      have : r = 0 := by omega
      subst this
      rw [tx_of K _ _ 0 (Nat.succ_pos d)]
      show K.add c (K.mul (K.neg c) K.one) = K.zero
      rw [mul_one', add_neg']
    let Z : TruncPoly K (d + 1) := fun _ => K.zero
    have hnZ : tpow K _ n (d + 1) = Z := by
      funext i
      exact (tx_of K _ _ i.val i.isLt).symm.trans (tpow_ord K _ n hn (d + 1) i.val i.isLt)
    have hZ : φ.toFun Z = fun _ => K.zero := by
      have : Z = truncSmul K _ K.zero Z := by
        funext i
        show K.zero = K.mul K.zero K.zero
        rw [zero_mul']
      rw [this, φ.map_smul]
      funext i
      exact zero_mul' K _
    have hyZ : tpow K m y (d + 1) = fun _ => K.zero := by
      rw [← hy, ← hom_tpow, hnZ, hZ]
    have hm0 : 0 < m := by omega
    have hm1 : 1 < m := by omega
    have hy0 : tx K m y 0 = K.zero := by
      refine Classical.byContradiction (fun hne => ?_)
      have := tpow_const K m hm0 y hne (d + 1)
      rw [hyZ] at this
      exact this (dif_pos hm0)
    have hyo : HasOrderGe K (tx K m y) 1 := by
      intro r hr
      have : r = 0 := by omega
      subst this
      exact hy0
    have hy1 : tx K m y 1 = K.one := by
      rw [tx_of K m _ 1 hm1]
      show K.add K.one (K.mul (K.neg c) K.zero) = K.one
      rw [mul_zero', add_zero']
    have := tpow_lead K m y hyo hy1 (d + 1) hm
    rw [hyZ] at this
    exact K.one_ne_zero (this.symm.trans (dif_pos hm))
  · intro hm
    refine ⟨⟨fun p i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩, rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩, fun y => ⟨fun i => if h : i.val < m then y ⟨i.val, h⟩
      else K.zero, ?_⟩⟩
    funext i
    exact dif_pos i.isLt

theorem part2 (n k : Nat) (f g : CurveGermMap K n k) (h : ContactEquiv K f g) (d : Nat) :
    HasCurveOfOrderGe K f d ↔ HasCurveOfOrderGe K g d := by
  obtain ⟨Φ, Φinv, _, h2, h3⟩ := h
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨⟨A, hA⟩, _⟩ := h3 γ
    refine ⟨Φ γ, fun j r hr => ?_⟩
    rw [hA j]
    exact sum_zero K k _ (fun i => psMul_ord K _ _ 0 d (ord_zero K _) (hγ i) r (by omega))
  · rintro ⟨η, hη⟩
    obtain ⟨_, ⟨B, hB⟩⟩ := h3 (Φinv η)
    refine ⟨Φinv η, fun i r hr => ?_⟩
    rw [hB i]
    refine sum_zero K k _ (fun j => ?_)
    rw [h2 η]
    exact psMul_ord K _ _ 0 d (ord_zero K _) (hη j) r (by omega)

theorem fin2 (i : Fin 2) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  rcases i with ⟨_ | _ | n, h⟩
  · left; rfl
  · right; rfl
  · omega

def ps1 : PS1 K := fun r => if r = 0 then K.one else K.zero
def ps0 : PS1 K := fun _ => K.zero

theorem psMul_one_left (p : PS1 K) (r : Nat) : psMul K (ps1 K) p r = p r := by
  unfold psMul
  rw [sum_single K _ _ 0 (Nat.succ_pos r)]
  · show K.mul K.one (p (r - 0)) = p r
    rw [K.one_mul, Nat.sub_zero]
  · intro j hj
    show K.mul (if j.val = 0 then K.one else K.zero) _ = _
    rw [if_neg hj, zero_mul']

theorem psMul_zero_left (p : PS1 K) (r : Nat) : psMul K (ps0 K) p r = K.zero :=
  sum_zero K _ _ (fun _ => zero_mul' K _)

theorem psMul_sub_add (x w y : PS1 K) (r : Nat) :
    K.add (psMul K (psAdd K x (psNeg K w)) y r) (psMul K w y r) = psMul K x y r := by
  unfold psMul
  rw [← sum_add]
  apply congrArg
  funext j
  rw [← right_distrib']
  show K.mul (K.add (K.add (x j.val) (K.neg (w j.val))) (w j.val)) _ = _
  rw [K.add_assoc, K.add_left_neg, add_zero']

theorem sum2 (F : Fin 2 → K.carrier) :
    domSumFin K 2 F = K.add (F ⟨0, by decide⟩) (F ⟨1, by decide⟩) := by
  show K.add (K.add K.zero _) _ = _
  rw [K.zero_add]

def mk2 (a b : PS1 K) : Fin 2 → PS1 K := fun i => if i.val = 0 then a else b

def phiF (γ : Fin 2 → PS1 K) : Fin 2 → PS1 K :=
  mk2 K (psAdd K (γ ⟨0, by decide⟩) (psNeg K (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩))))
    (γ ⟨1, by decide⟩)

def phiI (γ : Fin 2 → PS1 K) : Fin 2 → PS1 K :=
  mk2 K (psAdd K (γ ⟨0, by decide⟩) (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩)))
    (γ ⟨1, by decide⟩)

theorem sq_ord (y : PS1 K) (hy : y 0 = K.zero) : HasOrderGe K (psMul K y y) 2 := by
  have h1 : HasOrderGe K y 1 := by
    intro r hr
    have : r = 0 := by omega
    subst this
    exact hy
  exact psMul_ord' K y y 1 1 h1 h1

def phiR (γ : RegCurve K 2) : RegCurve K 2 :=
  ⟨phiF K γ.val, by
    obtain ⟨γ, hz, i, hi⟩ := γ
    have hs := sq_ord K _ (hz ⟨1, by decide⟩)
    refine ⟨fun i => ?_, ?_⟩
    · rcases fin2 i with rfl | rfl
      · show K.add (γ ⟨0, by decide⟩ 0) (K.neg (psMul K _ _ 0)) = K.zero
        rw [hz, hs 0 (by decide), neg_zero', K.zero_add]
      · exact hz _
    · rcases fin2 i with rfl | rfl
      · refine ⟨⟨0, by decide⟩, ?_⟩
        show K.add (γ ⟨0, by decide⟩ 1) (K.neg (psMul K _ _ 1)) ≠ K.zero
        rw [hs 1 (by decide), neg_zero', add_zero']
        exact hi
      · exact ⟨⟨1, by decide⟩, hi⟩⟩

def phiIR (γ : RegCurve K 2) : RegCurve K 2 :=
  ⟨phiI K γ.val, by
    obtain ⟨γ, hz, i, hi⟩ := γ
    have hs := sq_ord K _ (hz ⟨1, by decide⟩)
    refine ⟨fun i => ?_, ?_⟩
    · rcases fin2 i with rfl | rfl
      · show K.add (γ ⟨0, by decide⟩ 0) (psMul K _ _ 0) = K.zero
        rw [hz, hs 0 (by decide), K.zero_add]
      · exact hz _
    · rcases fin2 i with rfl | rfl
      · refine ⟨⟨0, by decide⟩, ?_⟩
        show K.add (γ ⟨0, by decide⟩ 1) (psMul K _ _ 1) ≠ K.zero
        rw [hs 1 (by decide), add_zero']
        exact hi
      · exact ⟨⟨1, by decide⟩, hi⟩⟩

def amat (j i : Fin 2) : PS1 K := if i.val = j.val then ps1 K else ps0 K

theorem contact : ContactEquiv K (exampleF K) (whitneyG K) := by
  refine ⟨phiR K, phiIR K, fun γ => ?_, fun γ => ?_, fun γ => ⟨⟨amat K, fun j => ?_⟩,
    ⟨amat K, fun i => ?_⟩⟩⟩
  · apply Subtype.ext
    funext i r
    rcases fin2 i with rfl | rfl
    · show K.add (K.add (γ.val ⟨0, by decide⟩ r) (K.neg (psMul K _ _ r))) (psMul K _ _ r) = _
      rw [K.add_assoc]
      exact (congrArg (K.add _) (K.add_left_neg _)).trans (add_zero' K _)
    · rfl
  · apply Subtype.ext
    funext i r
    rcases fin2 i with rfl | rfl
    · show K.add (K.add (γ.val ⟨0, by decide⟩ r) (psMul K _ _ r)) (K.neg (psMul K _ _ r)) = _
      rw [K.add_assoc]
      exact (congrArg (K.add _) (add_neg' K _)).trans (add_zero' K _)
    · rfl
  · funext r
    rw [sum2]
    rcases fin2 j with rfl | rfl
    · show _ = K.add (psMul K (ps1 K) _ r) (psMul K (ps0 K) _ r)
      rw [psMul_one_left, psMul_zero_left, add_zero']
      rfl
    · show _ = K.add (psMul K (ps0 K) _ r) (psMul K (ps1 K) _ r)
      rw [psMul_one_left, psMul_zero_left, K.zero_add]
      show K.add (psMul K (psMul K (γ.val ⟨1, by decide⟩) (γ.val ⟨1, by decide⟩))
        (γ.val ⟨1, by decide⟩) r) (psMul K (psAdd K (γ.val ⟨0, by decide⟩)
        (psNeg K (psMul K (γ.val ⟨1, by decide⟩) (γ.val ⟨1, by decide⟩))))
        (γ.val ⟨1, by decide⟩) r) = _
      rw [K.add_comm]
      exact psMul_sub_add K _ _ _ r
  · funext r
    rw [sum2]
    rcases fin2 i with rfl | rfl
    · show _ = K.add (psMul K (ps1 K) _ r) (psMul K (ps0 K) _ r)
      rw [psMul_one_left, psMul_zero_left, add_zero']
      rfl
    · show _ = K.add (psMul K (ps0 K) _ r) (psMul K (ps1 K) _ r)
      rw [psMul_one_left, psMul_zero_left, K.zero_add]
      show _ = K.add (psMul K (psMul K (γ.val ⟨1, by decide⟩) (γ.val ⟨1, by decide⟩))
        (γ.val ⟨1, by decide⟩) r) (psMul K (psAdd K (γ.val ⟨0, by decide⟩)
        (psNeg K (psMul K (γ.val ⟨1, by decide⟩) (γ.val ⟨1, by decide⟩))))
        (γ.val ⟨1, by decide⟩) r)
      rw [K.add_comm]
      exact (psMul_sub_add K _ _ _ r).symm

theorem wg_core (u v : PS1 K) (hu : HasOrderGe K u 4) (hv : HasOrderGe K v 1)
    (hv1 : v 1 ≠ K.zero) :
    K.add (psMul K (psMul K v v) v 3) (psMul K u v 3) ≠ K.zero := by
  have h2 : HasOrderGe K (psMul K v v) 2 := psMul_ord' K v v 1 1 hv hv
  have e1 : psMul K v v 2 = K.mul (v 1) (v 1) := psMul_lead K v v 1 1 hv hv
  have e2 : psMul K (psMul K v v) v 3 = K.mul (psMul K v v 2) (v 1) :=
    psMul_lead K _ v 2 1 h2 hv
  have e3 : psMul K u v 3 = K.zero := psMul_ord K u v 4 0 hu (ord_zero K _) 3 (by decide)
  rw [e2, e1, e3, add_zero']
  exact mul_ne_zero' K (mul_ne_zero' K hv1 hv1) hv1

theorem noWG4 : ¬ HasCurveOfOrderGe K (whitneyG K) 4 := by
  rintro ⟨⟨γ, hz, i, hi⟩, h⟩
  have h0 := h ⟨0, by decide⟩
  have hu : HasOrderGe K (γ ⟨0, by decide⟩) 4 := h0
  have hv : HasOrderGe K (γ ⟨1, by decide⟩) 1 := by
    intro r hr
    have : r = 0 := by omega
    subst this
    exact hz _
  have hv1 : γ ⟨1, by decide⟩ 1 ≠ K.zero := by
    rcases fin2 i with rfl | rfl
    · exact absurd (hu 1 (by decide)) hi
    · exact hi
  exact wg_core K _ _ hu hv hv1 (h ⟨1, by decide⟩ 3 (by decide))

theorem part3a : (∃ γ : RegCurve K 2,
          γ.val = curveT2T K ∧
          GermOrderGeAlong K (exampleF K) γ 3 ∧
          exampleF K γ.val ⟨1, by decide⟩ 3 = K.one) ∧
       ¬ HasCurveOfOrderGe K (exampleF K) 4 := by
  have hx : HasOrderGe K (curveT2T K ⟨0, by decide⟩) 2 := by
    intro r hr
    rcases r with _ | _ | r
    · rfl
    · rfl
    · omega
  have hy : HasOrderGe K (curveT2T K ⟨1, by decide⟩) 1 := by
    intro r hr
    rcases r with _ | r
    · rfl
    · omega
  have hy1 : curveT2T K ⟨1, by decide⟩ 1 = K.one := rfl
  have hx2 : curveT2T K ⟨0, by decide⟩ 2 = K.one := rfl
  refine ⟨⟨⟨curveT2T K, fun i => ?_, ⟨⟨1, by decide⟩, ?_⟩⟩, rfl, fun j r hr => ?_, ?_⟩, ?_⟩
  · rcases fin2 i with rfl | rfl
    · rfl
    · rfl
  · rw [hy1]; exact K.one_ne_zero
  · rcases fin2 j with rfl | rfl
    · show K.add (curveT2T K ⟨0, by decide⟩ r) (K.neg (psMul K _ _ r)) = K.zero
      by_cases hr2 : r < 2
      · rw [hx r hr2, psMul_ord K _ _ 1 1 hy hy r hr2, neg_zero', K.zero_add]
      · have : r = 2 := by omega
        subst this
        rw [hx2, psMul_lead K _ _ 1 1 hy hy, hy1, K.one_mul, add_neg']
    · exact psMul_ord K _ _ 2 1 hx hy r hr
  · show psMul K _ _ (2 + 1) = K.one
    rw [psMul_lead K _ _ 2 1 hx hy, hx2, hy1, K.one_mul]
  · intro hc
    exact noWG4 K ((part2 K 2 2 _ _ (contact K) 4).mp hc)

theorem part3c (h3 : K.add K.one (K.add K.one K.one) ≠ K.zero) :
    ∃ η : RegCurve K 2,
         η.val = foldCurveEta K ∧
         GermOrderGeAlong K (whitneyG K) η 2 ∧
         ¬ GermOrderGeAlong K (whitneyG K) η 3 := by
  have hu : HasOrderGe K (foldCurveEta K ⟨0, by decide⟩) 2 := by
    intro r hr
    rcases r with _ | _ | r
    · rfl
    · rfl
    · omega
  have hv : HasOrderGe K (foldCurveEta K ⟨1, by decide⟩) 1 := by
    intro r hr
    rcases r with _ | r
    · rfl
    · omega
  refine ⟨⟨foldCurveEta K, fun i => ?_, ⟨⟨1, by decide⟩, K.one_ne_zero⟩⟩, rfl, fun j r hr => ?_,
    fun h => ?_⟩
  · rcases fin2 i with rfl | rfl
    · rfl
    · rfl
  · rcases fin2 j with rfl | rfl
    · exact hu r hr
    · show K.add (psMul K (psMul K _ _) _ r) (psMul K _ _ r) = K.zero
      rw [psMul_ord K _ _ 2 1 (psMul_ord' K _ _ 1 1 hv hv) hv r (by omega),
        psMul_ord K _ _ 2 1 hu hv r (by omega), K.zero_add]
  · have h0 := h ⟨0, by decide⟩ 2 (by decide)
    have h0' : K.neg (K.add K.one (K.add K.one K.one)) = K.zero := h0
    exact h3 (neg_eq_zero' K h0')

theorem has3 : HasCurveOfOrderGe K (whitneyG K) 3 := by
  have hu : HasOrderGe K (ps0 K) 3 := fun _ _ => rfl
  let v : PS1 K := fun r => if r = 1 then K.one else K.zero
  have hv : HasOrderGe K v 1 := by
    intro r hr
    rcases r with _ | r
    · rfl
    · omega
  refine ⟨⟨mk2 K (ps0 K) v, fun i => ?_, ⟨⟨1, by decide⟩, K.one_ne_zero⟩⟩, fun j r hr => ?_⟩
  · rcases fin2 i with rfl | rfl
    · rfl
    · rfl
  · rcases fin2 j with rfl | rfl
    · rfl
    · show K.add (psMul K (psMul K v v) v r) (psMul K (ps0 K) v r) = K.zero
      rw [psMul_ord K _ _ 2 1 (psMul_ord' K _ _ 1 1 hv hv) hv r (by omega),
        psMul_zero_left, K.zero_add]

end

end OMA.H_mo_426059

theorem OMA.solution : type_of% @OMA.S_mo_426059.main := by
  exact ⟨fun K d m => OMA.H_mo_426059.part1 K d m,
    fun K n k f g h d => OMA.H_mo_426059.part2 K n k f g h d,
    fun K => OMA.H_mo_426059.part3a K, fun K => OMA.H_mo_426059.contact K,
    fun K h => OMA.H_mo_426059.part3c K h,
    OMA.H_mo_426059.has3 _, OMA.H_mo_426059.noWG4 _,
    OMA.H_mo_426059.part3c _
      (fun h => absurd (show Int.add 1 (Int.add 1 1) = (0 : Int) from h) (by decide))⟩
