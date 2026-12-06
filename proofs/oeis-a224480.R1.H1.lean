import OMAReductions.R_oeis_a224480_R1
import Mathlib
open Polynomial

private noncomputable def readPoly (B : Nat) : Nat → Nat → Nat[X]
  | 0, _ => 0
  | n+1, a => (readPoly B n (a/B))*X + C (a%B)

private theorem readPoly_eval {B n a : Nat} (ha : a < B^n) :
    (readPoly B n a).eval B = a := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by simpa using ha
    simp [readPoly, he]
  | succ n ih =>
    have hb : 0 < B ∨ n = 0 := by
      by_cases h : 0 < B
      · exact Or.inl h
      · have : B = 0 := by omega
        subst B
        simp at ha
    rcases hb with hb | e
    · have hsmall : a / B < B^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using ha)
      simp only [readPoly, eval_add, eval_mul, eval_X, eval_C, ih hsmall]
      simpa only [Nat.mul_comm] using Nat.div_add_mod a B
    · subst n
      by_cases hb : 0 < B
      · have ha' : a < B := by simpa using ha
        simp [readPoly, Nat.mod_eq_of_lt ha']
      · have : B = 0 := by omega
        subst B
        simp at ha

private theorem readPoly_coeff (B n a i : Nat) :
    (readPoly B n a).coeff i = if i < n then a / B^i % B else 0 := by
  induction n generalizing a i with
  | zero => simp [readPoly]
  | succ n ih =>
    cases i with
    | zero => simp [readPoly]
    | succ i =>
      simp only [readPoly, coeff_add, coeff_mul_X, coeff_C_succ, add_zero, ih, Nat.succ_lt_succ_iff]
      rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem eval_slot {B : Nat} (hb : 0 < B) (p : Nat[X])
    (hp : ∀ i, p.coeff i < B) : ∀ i, p.eval B / B^i % B = p.coeff i
  | 0 => by
    have he := congrArg (eval B) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at he
    rw [← he, pow_zero, Nat.div_one, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hp 0)]
  | i+1 => by
    have he := congrArg (eval B) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at he
    have hdiv : p.eval B / B = p.divX.eval B := by
      rw [← he, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (hp 0), add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, eval_slot hb p.divX (fun j => by simpa only [coeff_divX] using hp (j+1)), coeff_divX]

private theorem eval_inj_slots {B : Nat} (hb : 0 < B) {p q : Nat[X]}
    (hp : ∀ i, p.coeff i < B) (hq : ∀ i, q.coeff i < B) (h : p.eval B = q.eval B) : p = q := by
  ext i
  rw [← eval_slot hb p hp i, h, eval_slot hb q hq i]
private theorem slots_mul {p q : Nat[X]} {a b k : Nat}
    (hp : ∀ i, p.coeff i ≤ a) (hq : ∀ i, q.coeff i ≤ b) :
    (p*q).coeff k ≤ (k+1)*(a*b) := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal k, a*b :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul (hp x.1) (hq x.2))
    _ = _ := by simp

private theorem reduceEvalNat {B n R Q : Nat} {left neg : Nat[X]}
    (hb : 0 < B) (hR : R < B^n) (hQ : Q < B^n)
    (h : left.eval B + neg.eval B * Q = R + B^n * Q)
    (hs : ∀ i, (left + neg * readPoly B n Q).coeff i < B) :
    left + neg * readPoly B n Q = readPoly B n R + X^n * readPoly B n Q := by
  apply eval_inj_slots hb hs
  · intro i
    rw [coeff_add, coeff_X_pow_mul', readPoly_coeff, readPoly_coeff]
    by_cases hi : i < n
    · have hnot : ¬ n ≤ i := by omega
      simp [hi,hnot,Nat.mod_lt _ hb]
    · have hle : n ≤ i := by omega
      simp [hi,hle]
      split <;> simp [Nat.mod_lt _ hb, hb]
  · simpa only [eval_add, eval_mul, eval_pow, eval_X, readPoly_eval hR, readPoly_eval hQ] using h

private theorem reduceModZMod {q B n R Q : Nat} {left neg : Nat[X]}
    (hb : 0 < B) (hR : R < B^n) (hQ : Q < B^n)
    (h : left.eval B + neg.eval B * Q = R + B^n * Q)
    (hs : ∀ i, (left + neg * readPoly B n Q).coeff i < B) :
    let fm := Nat.castRingHom (ZMod q)
    let f := X^n - neg.map fm
    AdjoinRoot.mk f (left.map fm) = AdjoinRoot.mk f ((readPoly B n R).map fm) := by
  dsimp only
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨(readPoly B n Q).map (Nat.castRingHom (ZMod q)), ?_⟩
  have he := congrArg (Polynomial.map (Nat.castRingHom (ZMod q))) (reduceEvalNat hb hR hQ h hs)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at he
  linear_combination he

private theorem normEvalNat {B n q A R T : Nat} (hb : 0 < B)
    (ha : A < B^n) (hr : R < B^n) (ht : T < B^n) (h : A = R + q*T)
    (hs : ∀ i, (readPoly B n R).coeff i + q*(readPoly B n T).coeff i < B) :
    (readPoly B n A).map (Nat.castRingHom (ZMod q)) =
      (readPoly B n R).map (Nat.castRingHom (ZMod q)) := by
  have he : readPoly B n A = readPoly B n R + C q * readPoly B n T := by
    apply eval_inj_slots hb
    · intro i
      rw [readPoly_coeff]
      split <;> simp [Nat.mod_lt _ hb, hb]
    · intro i
      simpa only [coeff_add, coeff_C_mul] using hs i
    · simpa only [eval_add,eval_mul,eval_C,readPoly_eval ha,readPoly_eval hr,readPoly_eval ht] using h
  rw [he, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  have hz : (Nat.castRingHom (ZMod q)) q = 0 := ZMod.natCast_self q
  simp [hz]
private def highMask (w s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^w * highMask w s n + (2^w-2^s)

private theorem guardBit {w s : ℕ} (hsw : s ≤ w) {j : ℕ} (hsj : s ≤ j) (hjw : j < w) :
    Nat.testBit (2^w-2^s) j = true := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hsw
  have he : 2^(s+d)-2^s = (2^d-1)*2^s := by
    rw [pow_add, Nat.sub_mul, one_mul, Nat.mul_comm (2^d)]
  rw [he, Nat.mul_comm]
  have h := Nat.testBit_two_pow_mul_add (2^d-1) (b := 0) (i := s) (by positivity) j
  simpa [show ¬ j < s by omega, show j-s < d by omega] using h


private theorem mask_bit {w s n i j : ℕ} (hin : i < n) (hsj : s ≤ j) (hjw : j < w) :
    Nat.testBit (highMask w s n) (j+w*i) = true := by
  have hsw : s ≤ w := by omega
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hlow : 2^w-2^s < 2^w := Nat.sub_lt (by positivity) (by positivity)
    rw [highMask, Nat.testBit_two_pow_mul_add _ hlow]
    cases i with
    | zero => simpa [hjw] using guardBit hsw hsj hjw
    | succ i =>
      have hn : ¬ j + w*(i+1) < w := by rw [Nat.mul_succ]; omega
      have he : j + w*(i+1) - w = j+w*i := by rw [Nat.mul_succ]; omega
      rw [if_neg hn, he]
      exact ih (by omega)

private theorem mask_bound {w s n A : ℕ} (guard : A &&& highMask w s n = 0) (i : ℕ) :
    (readPoly (2^w) n A).coeff i < 2^s := by
  rw [readPoly_coeff]
  split
  next hi =>
    rw [← pow_mul]
    apply Nat.lt_pow_two_of_testBit
    intro j hsj
    rw [Nat.testBit_mod_two_pow]
    by_cases hjw : j < w
    · simp only [hjw, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
      have h := congrArg (fun x : ℕ => x.testBit (j+w*i)) guard
      simpa only [Nat.testBit_and, mask_bit hi hsj hjw, Bool.and_true, Nat.zero_testBit] using h
    · simp [hjw]
  next => positivity
private theorem packed_lt {B : ℕ} (hB : 0 < B) (n A i : ℕ) :
    (readPoly B n A).coeff i < B := by
  rw [readPoly_coeff]
  split
  · exact Nat.mod_lt _ hB
  · exact hB

private theorem packMul {B j k h a b ca cb : ℕ} (hB : 0 < B)
    (ha : a < B^j) (hb : b < B^k) (hab : a*b < B^h)
    (ha' : ∀ i, (readPoly B j a).coeff i ≤ ca)
    (hb' : ∀ i, (readPoly B k b).coeff i ≤ cb)
    (hc : h*(ca*cb) < B) (hs : j+k ≤ h+1) :
    readPoly B j a * readPoly B k b = readPoly B h (a*b) := by
  refine eval_inj_slots hB ?_ (packed_lt hB _ _) ?_
  · intro i
    by_cases hi : i < h
    · exact lt_of_le_of_lt (slots_mul ha' hb') (lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (by omega)) hc)
    · rw [coeff_mul, Finset.sum_eq_zero]
      · exact hB
      · intro ij hij
        have his := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hj : ij.1 < j
        · have hk : ¬ ij.2 < k := by omega
          simp [readPoly_coeff, hk]
        · simp [readPoly_coeff, hj]
  · rw [eval_mul, readPoly_eval ha, readPoly_eval hb, readPoly_eval hab]

private theorem appendRead {B j k a b : ℕ} (hB : 0 < B) (ha : a < B^j) (hb : b < B^k) :
    readPoly B (j+k) (a + B^j*b) = readPoly B j a + X^j * readPoly B k b := by
  have hh : a + B^j*b < B^(j+k) := by
    rw [pow_add]
    calc
      _ < B^j + B^j*b := Nat.add_lt_add_right ha _
      _ = B^j*(b+1) := by ring
      _ ≤ B^j*B^k := Nat.mul_le_mul_left _ (by omega)
  refine eval_inj_slots hB (packed_lt hB _ _) ?_ ?_
  · intro i
    rw [coeff_add, coeff_X_pow_mul', readPoly_coeff, readPoly_coeff]
    by_cases hi : i < j
    · simp [hi, (show ¬ j ≤ i by omega), Nat.mod_lt _ hB]
    · simp only [hi, if_false, zero_add, show j ≤ i by omega, if_true]
      split <;> simp [hB, Nat.mod_lt _ hB]
  · rw [readPoly_eval hh, eval_add, eval_mul, eval_pow, eval_X, readPoly_eval ha, readPoly_eval hb]

private theorem guardedReduce {q w n h A neg Q R s t : ℕ}
    (ha : A < (2^w)^h) (hn : neg < (2^w)^n)
    (hQ : Q < (2^w)^n) (hR : R < (2^w)^n)
    (hq : A + neg*Q = R + (2^w)^n*Q)
    (ag : A &&& highMask w s h = 0) (ng : neg &&& highMask w t n = 0)
    (qg : Q &&& highMask w s n = 0)
    (hc : 2^s + (2*n) * (2^t * 2^s) < 2^w) :
    let fm := Nat.castRingHom (ZMod q)
    let f := X^n - (readPoly (2^w) n neg).map fm
    AdjoinRoot.mk f ((readPoly (2^w) h A).map fm) =
      AdjoinRoot.mk f ((readPoly (2^w) n R).map fm) := by
  have hB : 0 < (2 : ℕ)^w := by positivity
  apply reduceModZMod hB hR hQ
  · simpa only [readPoly_eval ha, readPoly_eval hn] using hq
  · intro i
    rw [coeff_add]
    have hb := mask_bound ag i
    suffices hd : (readPoly (2^w) n neg * readPoly (2^w) n Q).coeff i ≤ (2*n)*(2^t*2^s) by omega
    by_cases hi : i+1 ≤ 2*n
    · exact (slots_mul (fun j => (mask_bound ng j).le) (fun j => (mask_bound qg j).le)).trans
        (Nat.mul_le_mul_right _ hi)
    · rw [coeff_mul, Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro ij hij
        have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hj : ij.1 < n
        · have hk : ¬ ij.2 < n := by omega
          simp [readPoly_coeff, hk]
        · simp [readPoly_coeff, hj]

private theorem guardedNorm {q w n A R T s t : ℕ}
    (ha : A < (2^w)^n) (hr : R < (2^w)^n) (ht : T < (2^w)^n) (he : A = R + q*T)
    (rg : R &&& highMask w s n = 0) (tg : T &&& highMask w t n = 0)
    (hc : 2^s + q*2^t < 2^w) :
    (readPoly (2^w) n A).map (Nat.castRingHom (ZMod q)) =
      (readPoly (2^w) n R).map (Nat.castRingHom (ZMod q)) := by
  apply normEvalNat (by positivity) ha hr ht he
  intro i
  have hr' := mask_bound rg i
  have ht' := Nat.mul_le_mul_left q (mask_bound tg i).le
  omega
private def fastHighMask (w s n : ℕ) : ℕ :=
  ((2^w)^n-1) / (2^w-1) * (2^w-2^s)

private theorem fastHighMask_eq (w s n : ℕ) : fastHighMask w s n = highMask w s n := by
  let B := (2 : ℕ)^w
  let d := B - 2^s
  have hm (r : ℕ) : highMask w s r = (∑ i ∈ Finset.range r, B^i) * d := by
    induction r with
    | zero => simp [highMask]
    | succ r ih =>
      rw [highMask, ih, Finset.sum_range_succ', add_mul, pow_zero, one_mul]
      simp only [pow_succ', ← Finset.mul_sum]
      change B * ((∑ i ∈ Finset.range r, B^i) * d) + d =
        (B * (∑ i ∈ Finset.range r, B^i)) * d + d
      rw [mul_assoc]
  change (B^n-1)/(B-1)*d = highMask w s n
  rw [hm]
  by_cases hb : 1 < B
  · have hb1 : B-1+1 = B := by omega
    have ge := geom_sum_mul_add (B-1) n
    rw [hb1] at ge
    have ge1 : B^n-1 = (∑ i ∈ Finset.range n, B^i)*(B-1) := by omega
    rw [ge1, Nat.mul_div_cancel _ (by omega : 0 < B-1)]
  · have hB : 0 < B := by dsimp [B]; positivity
    have hd : d = 0 := by
      dsimp [d]
      have hs : 0 < (2:ℕ)^s := by positivity
      omega
    simp [hd]
private structure PConfig where
  q : ℕ
  n : ℕ
  w : ℕ
  k : ℕ
  m : ℕ
  quoMask : ℕ
  neg : ℕ
  rev : ℕ
  s : ℕ
  t : ℕ
  u : ℕ

private def PConfig.B (c : PConfig) : ℕ := 2^c.w
private def PConfig.modl (c : PConfig) : ℕ := c.B^c.n - c.neg

private def packSmall (c : PConfig) (u n a : ℕ) : Bool :=
  decide (a < c.B^n) && decide (a &&& fastHighMask c.w u n = 0)

private theorem packSmall_bounds {c : PConfig} {u n a : ℕ}
    (ok : packSmall c u n a = true) :
    a < c.B^n ∧ ∀ i, (readPoly c.B n a).coeff i < 2^u := by
  simp only [packSmall, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1,mask_bound (by simpa only [fastHighMask_eq] using ok.2)⟩

private def normChecked (c : PConfig) (n a : ℕ) : Option ℕ :=
  let t := (((a*c.m) >>> c.k) &&& c.quoMask)
  let b := a - c.q*t
  if c.q*t ≤ a && a < c.B^n && packSmall c c.u n b && packSmall c c.s n t &&
      2^c.u + c.q*2^c.s < c.B then some b else none

private def quoCandidate (c : PConfig) (a : ℕ) : Option ℕ :=
  normChecked c c.n ((((a >>> (c.w*c.n)) * c.rev) >>> (c.w*(c.n-1))) % c.B^c.n)

private def injectQuo (c : PConfig) (a z : ℕ) : Option ℕ := do
  let t := a+c.neg*z
  if packSmall c c.s (c.n+c.n) a && packSmall c c.u c.n c.neg && packSmall c c.u c.n z &&
      2^c.s + (2*c.n)*(2^c.u*2^c.u) < c.B && t < c.B^(c.n+c.n) then
    let w ← normChecked c (c.n+c.n) t
    if w / c.B^c.n = z then some (w % c.B^c.n) else none
  else none

private def mulChecked (c : PConfig) (a b : ℕ) : Option ℕ := do
  if packSmall c c.u c.n a && packSmall c c.u c.n b &&
      (c.n+c.n)*(2^c.u*2^c.u) < c.B && a*b < c.B^(c.n+c.n) then
    let z ← quoCandidate c (a*b)
    injectQuo c (a*b) z
  else none

private def powChecked (c : PConfig) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, e, _, acc => if e = 0 then some acc else none
  | fuel+1, e, a, acc => do
    if e = 0 then return acc
    let acc' ← (if e % 2 = 1 then mulChecked c acc a else some acc)
    if e = 1 then return acc'
    let a' ← mulChecked c a a
    powChecked c fuel (e/2) a' acc'

private def composeChecked (c : PConfig) (baby f g : ℕ) : Option ℕ := do
  if baby = 0 then none else do
    let mut powers := #[1]
    for _ in [:baby] do
      let prev ← powers.back?
      let next ← mulChecked c prev g
      powers := powers.push next
    let giant ← powers[baby]?
    let mut out := 0
    let groups := (c.n+baby-1)/baby
    for l in [:groups] do
      let off := (groups-1-l)*baby
      let mut group := 0
      for i in [:baby] do
        let digit := (f >>> (c.w*(off+i))) % c.B
        let p ← powers[i]?
        group := group + digit * p
      let hi ← if out = 0 then some 0 else mulChecked c out giant
      let next ← normChecked c c.n (hi + group)
      out := next
    return out

private def frobChecked (c : PConfig) (baby f1 : ℕ) : ℕ → ℕ → Option ℕ
  | 0, e => if e = 0 then some c.B else none
  | fuel+1, e => do
    if e = 0 then return c.B
    if e = 1 then return f1
    let h ← frobChecked c baby f1 fuel (e/2)
    let even ← composeChecked c baby h h
    if e % 2 = 0 then return even
    composeChecked c baby f1 even
private noncomputable def PConfig.f (c : PConfig) : (ZMod c.q)[X] :=
  X^c.n - (readPoly c.B c.n c.neg).map (Nat.castRingHom (ZMod c.q))

private noncomputable def semAt (c : PConfig) (n a : ℕ) : AdjoinRoot c.f :=
  AdjoinRoot.mk c.f ((readPoly c.B n a).map (Nat.castRingHom (ZMod c.q)))

private theorem semAppend {c : PConfig} {j k a b : ℕ} (ha : a < c.B^j) (hb : b < c.B^k) :
    semAt c (j+k) (a+c.B^j*b) = semAt c j a + AdjoinRoot.root c.f ^ j * semAt c k b := by
  have hB : 0 < c.B := by unfold PConfig.B; positivity
  rw [semAt, appendRead hB ha hb]
  simp [semAt]

private theorem normChecked_sound {c : PConfig} {n a b : ℕ} (h : normChecked c n a = some b) :
    b < c.B^n ∧ semAt c n a = semAt c n b := by
  simp only [normChecked] at h
  split at h
  next hgood =>
    injection h with he
    subst b
    simp only [Bool.and_eq_true, decide_eq_true_eq, packSmall, fastHighMask_eq, and_assoc] at hgood
    obtain ⟨hl,ha,hr,rg,ht,tg,hc⟩ := hgood
    refine ⟨hr,congrArg (AdjoinRoot.mk c.f) ?_⟩
    exact guardedNorm ha hr ht (Nat.sub_add_cancel hl).symm rg tg hc
  next => simp at h


private theorem unfoldOption {α β : Type} {x : Option α} {f : α → Option β} {r : β}
    (h : x >>= f = some r) : ∃ a, x = some a ∧ f a = some r := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a,rfl,h⟩

private theorem corrPoly {c : PConfig} {a z : ℕ}
    (ga : packSmall c c.s (c.n+c.n) a = true)
    (gn : packSmall c c.u c.n c.neg = true)
    (gz : packSmall c c.u c.n z = true)
    (hc : 2^c.s + (2*c.n)*(2^c.u*2^c.u) < c.B)
    (ht : a+c.neg*z < c.B^(c.n+c.n)) :
    readPoly c.B (c.n+c.n) (a+c.neg*z) =
      readPoly c.B (c.n+c.n) a + readPoly c.B c.n c.neg * readPoly c.B c.n z := by
  have hB : 0 < c.B := by unfold PConfig.B; positivity
  obtain ⟨ha,ap⟩ := packSmall_bounds ga
  obtain ⟨hn,np⟩ := packSmall_bounds gn
  obtain ⟨hz,zp⟩ := packSmall_bounds gz
  refine eval_inj_slots hB (packed_lt hB _ _) ?_ ?_
  · intro i
    rw [coeff_add]
    have hp : (readPoly c.B c.n c.neg * readPoly c.B c.n z).coeff i ≤ (2*c.n)*(2^c.u*2^c.u) := by
      by_cases hi : i+1 ≤ 2*c.n
      · exact (slots_mul (fun j => (np j).le) (fun j => (zp j).le)).trans (Nat.mul_le_mul_right _ hi)
      · rw [coeff_mul,Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro ij hij
          have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          by_cases hj : ij.1 < c.n
          · have hk : ¬ ij.2 < c.n := by omega
            simp [readPoly_coeff,hk]
          · simp [readPoly_coeff,hj]
    exact (Nat.add_lt_add_of_lt_of_le (ap i) hp).trans hc
  · rw [readPoly_eval ht,eval_add,eval_mul,readPoly_eval ha,readPoly_eval hn,readPoly_eval hz]

private theorem root_eq_neg (c : PConfig) : AdjoinRoot.root c.f ^ c.n = semAt c c.n c.neg := by
  have H : AdjoinRoot.mk c.f c.f = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk c.f ((X : (ZMod c.q)[X])^c.n - _) = 0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_X] at H
  exact sub_eq_zero.mp H

private theorem injectQuo_sound {c : PConfig} {a z r : ℕ} (ok : injectQuo c a z = some r) :
    r < c.B^c.n ∧ semAt c (c.n+c.n) a = semAt c c.n r := by
  have hB : 0 < c.B := by unfold PConfig.B; positivity
  simp only [injectQuo] at ok
  split at ok
  next g =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at g
    obtain ⟨ga,gn,gz,hc,ht⟩ := g
    obtain ⟨w,hw,eqr⟩ := unfoldOption ok
    split at eqr
    next he =>
      injection eqr with e
      subst r
      have hr : w % c.B^c.n < c.B^c.n := Nat.mod_lt _ (pow_pos hB _)
      obtain ⟨_,E⟩ := normChecked_sound hw
      have hw' : w = w % c.B^c.n + c.B^c.n*z := by
        rw [←he,Nat.mod_add_div]
      have L : semAt c (c.n+c.n) (a+c.neg*z) =
          semAt c (c.n+c.n) a + AdjoinRoot.root c.f ^ c.n * semAt c c.n z := by
        conv_lhs => unfold semAt; rw [corrPoly ga gn gz hc ht]
        rw [root_eq_neg]
        simp only [Polynomial.map_add,Polynomial.map_mul,map_add,map_mul,semAt]
      have R : semAt c (c.n+c.n) w =
          semAt c c.n (w % c.B^c.n) + AdjoinRoot.root c.f ^ c.n * semAt c c.n z := by
        conv_lhs => rw [hw']
        exact semAppend hr (packSmall_bounds gz).1
      exact ⟨hr,add_right_cancel (L.symm.trans (E.trans R))⟩
    next => simp at eqr
  next => simp at ok

private theorem mulChecked_sound {c : PConfig} {a b d : ℕ} (_hn : c.neg < c.B^c.n)
    (ok : mulChecked c a b = some d) : d < c.B^c.n ∧
      semAt c c.n a * semAt c c.n b = semAt c c.n d := by
  have hB : 0 < c.B := by unfold PConfig.B; positivity
  simp only [mulChecked] at ok
  split at ok
  next hg =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hg
    obtain ⟨ga,gb,hc,hab⟩ := hg
    obtain ⟨ha,g1⟩ := packSmall_bounds ga
    obtain ⟨hb,g2⟩ := packSmall_bounds gb
    have hprod := packMul hB ha hb hab (fun i => (g1 i).le) (fun i => (g2 i).le) hc (by omega)
    obtain ⟨z,_,hz⟩ := unfoldOption ok
    obtain ⟨hd,hs⟩ := injectQuo_sound hz
    refine ⟨hd, ?_⟩
    calc
      _ = semAt c (c.n+c.n) (a*b) := by
        change AdjoinRoot.mk c.f (_ : (ZMod c.q)[X]) * AdjoinRoot.mk c.f _ = _
        rw [← map_mul, ← Polynomial.map_mul, hprod]
        rfl
      _ = _ := hs
  next => simp at ok

private theorem powChecked_sound {c : PConfig} {fuel e a acc b : ℕ} (hn : c.neg < c.B^c.n)
    (ok : powChecked c fuel e a acc = some b) :
      semAt c c.n acc * semAt c c.n a ^ e = semAt c c.n b := by
  induction fuel generalizing e a acc with
  | zero =>
    by_cases hz : e = 0
    · subst e
      simp [powChecked] at ok
      simp [ok]
    · simp [powChecked,hz] at ok
  | succ fuel ih =>
    simp only [powChecked] at ok
    by_cases hz : e = 0
    · subst e
      simp at ok
      simp [ok]
    · rw [if_neg hz] at ok
      change ((if e%2=1 then mulChecked c acc a else some acc) >>= fun acc' =>
        if e=1 then some acc' else mulChecked c a a >>= fun aa =>
          powChecked c fuel (e/2) aa acc') = some b at ok
      obtain ⟨acc',hacc',hrest⟩ := unfoldOption ok
      have hacc : semAt c c.n acc * semAt c c.n a ^ (e % 2) = semAt c c.n acc' := by
        by_cases he : e % 2 = 1
        · rw [if_pos he] at hacc'
          simpa only [he,pow_one] using (mulChecked_sound hn hacc').2
        · rw [if_neg he] at hacc'
          have hz' : e % 2 = 0 := by omega
          cases hacc'
          simp [hz']
      by_cases ho : e = 1
      · subst e
        simp at hrest
        simpa [hrest] using hacc
      · rw [if_neg ho] at hrest
        obtain ⟨aa,haa,hnext⟩ := unfoldOption hrest
        have hs := (mulChecked_sound hn haa).2
        have hresult := ih hnext
        rw [← hacc, ← hs, ← sq, ← pow_mul, mul_assoc, ← pow_add] at hresult
        simpa only [Nat.mod_add_div] using hresult

private theorem semZero (c : PConfig) (n : ℕ) : semAt c n 0 = 0 := by
  have hz : readPoly c.B n 0 = 0 := by ext i; simp [readPoly_coeff]
  simp [semAt,hz]

private theorem semOne {c : PConfig} (hw : 0 < c.w) (hn : 0 < c.n) : semAt c c.n 1 = 1 := by
  have hB : 1 < c.B := Nat.one_lt_two_pow (by omega)
  have he : readPoly c.B c.n 1 = 1 := by
    ext i
    cases i with
    | zero => simp [readPoly_coeff, hn, Nat.mod_eq_of_lt hB]
    | succ i =>
      have hi := lt_of_lt_of_le hB (Nat.le_self_pow (by omega : i+1 ≠ 0) c.B)
      simp [readPoly_coeff, Nat.div_eq_of_lt hi, coeff_one]
  simp [semAt,he]

private theorem semX {c : PConfig} (hw : 0 < c.w) (hn : 1 < c.n) :
    semAt c c.n c.B = AdjoinRoot.root c.f := by
  have hB : 1 < c.B := Nat.one_lt_two_pow (by omega)
  have hP (i : ℕ) : c.B < c.B^(i+2) := by
    have h := Nat.pow_lt_pow_right hB (show 1 < i+2 by omega)
    simpa only [pow_one] using h
  have he : readPoly c.B c.n c.B = X := by
    ext i
    cases i with
    | zero => simp [readPoly_coeff]
    | succ i =>
      cases i with
      | zero => simp [readPoly_coeff, hn, Nat.div_self (by omega : 0 < c.B), Nat.mod_eq_of_lt hB]
      | succ i => simp [readPoly_coeff, Nat.div_eq_of_lt (hP i), coeff_X]
  simp [semAt,he]
private def powTable (c : PConfig) (g : ℕ) : ℕ → Option (ℕ × (ℕ → ℕ))
  | 0 => some (1, fun _ => 1)
  | s+1 => do
    let (a,t) ← powTable c g s
    let b ← mulChecked c a g
    return (b, fun i => if i = s+1 then b else t i)

private theorem powTable_sound {c : PConfig} {g s a : ℕ} {t : ℕ → ℕ}
    (hn : c.neg < c.B^c.n) (hw : 0 < c.w) (hn' : 0 < c.n)
    (ok : powTable c g s = some (a,t)) :
    semAt c c.n a = semAt c c.n g ^ s ∧
      ∀ i ≤ s, semAt c c.n (t i) = semAt c c.n g ^ i := by
  induction s generalizing a t with
  | zero =>
    simp only [powTable,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨by rw [pow_zero,semOne hw hn'], ?_⟩
    intro i hi
    have he : i = 0 := by omega
    rw [he,pow_zero,semOne hw hn']
  | succ s ih =>
    simp only [powTable] at ok
    obtain ⟨⟨b,t'⟩,hprev,h⟩ := unfoldOption ok
    obtain ⟨d,hd,h⟩ := unfoldOption h
    change some (d, fun i => if i = s+1 then d else t' i) = some (a,t) at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨e,et⟩ := ih hprev
    have hnew := (mulChecked_sound hn hd).2
    rw [e, ← pow_succ] at hnew
    refine ⟨hnew.symm, ?_⟩
    intro i hi
    change semAt c c.n (if i = s+1 then d else t' i) = _
    by_cases hz : i = s+1
    · rw [hz,if_pos rfl]; exact hnew.symm
    · rw [if_neg hz]; exact et i (by omega)

private def coefCode (c : PConfig) (a i : ℕ) : ℕ :=
  if i < c.n then (a >>> (c.w*i)) % c.B else 0

private theorem coefCode_eq (c : PConfig) (a i : ℕ) :
    coefCode c a i = (readPoly c.B c.n a).coeff i := by
  simp only [coefCode, readPoly_coeff, Nat.shiftRight_eq_div_pow, PConfig.B, ← pow_mul]

private theorem readPoly_sum (B n a : ℕ) :
    readPoly B n a = ∑ i ∈ Finset.range n, C ((readPoly B n a).coeff i)*X^i := by
  ext j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi.symm]
  · intro hj
    have hj' : ¬ j < n := by simpa using hj
    simp [readPoly_coeff, hj']
private def mixChecked (c : PConfig) (a b k : ℕ) : Option ℕ :=
  let r := a + k*b
  if packSmall c c.u c.n a && packSmall c c.u c.n b &&
      (1+k)*2^c.u < c.B && r < c.B^c.n then some r else none

private theorem mixChecked_sound {c : PConfig} {a b k r : ℕ}
    (ok : mixChecked c a b k = some r) :
    semAt c c.n r = semAt c c.n a + k * semAt c c.n b := by
  have hB : 0 < c.B := by unfold PConfig.B; positivity
  simp only [mixChecked] at ok
  split at ok
  next hg =>
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hg
    obtain ⟨ga,gb,hk,hr⟩ := hg
    obtain ⟨ha,ga⟩ := packSmall_bounds ga
    obtain ⟨hb,gb⟩ := packSmall_bounds gb
    have H : readPoly c.B c.n a + C k * readPoly c.B c.n b = readPoly c.B c.n (a+k*b) := by
      refine eval_inj_slots hB ?_ ?_ ?_
      · intro i
        rw [coeff_add, coeff_C_mul]
        calc
          _ ≤ 2^c.u+k*2^c.u := Nat.add_le_add (ga i).le (Nat.mul_le_mul_left _ (gb i).le)
          _ < c.B := by simpa [add_mul] using hk
      · intro i; simp only [readPoly_coeff]; split <;> simp [hB, Nat.mod_lt]
      · simp [readPoly_eval ha, readPoly_eval hb, readPoly_eval hr]
    rw [semAt, ← H]
    simp [semAt]
  next => simp at ok

private def linCode (c : PConfig) (len dig hi u : ℕ) (coef power : ℕ → ℕ) : Option ℕ :=
  let k := hi + (∑ i ∈ Finset.range len, coef (dig+i)*power i)
  if packSmall c u c.n hi && (1+len*2^c.u)*2^u < c.B &&
     (List.range len).all (fun i => decide (coef (dig+i) < 2^c.u) && packSmall c u c.n (power i)) &&
     k < c.B^c.n then some k else none

private theorem linCode_sound {c : PConfig} {len dig hi u a : ℕ} {coef power : ℕ → ℕ}
    (ok : linCode c len dig hi u coef power = some a) : semAt c c.n a =
      semAt c c.n hi + ∑ i ∈ Finset.range len, coef (dig+i)*semAt c c.n (power i) := by
  have hB : 0 < c.B := by unfold PConfig.B; positivity
  simp only [linCode] at ok
  split at ok
  next hg =>
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true,
      List.mem_range] at hg
    obtain ⟨hhi,hbnd,hrow,hsum⟩ := hg
    obtain ⟨hhi,hc⟩ := packSmall_bounds hhi
    have hrow' (i : ℕ) (h : i < len) := packSmall_bounds ((hrow i h).2)
    have he : readPoly c.B c.n hi + (∑ i ∈ Finset.range len, C (coef (dig+i)) * readPoly c.B c.n (power i)) =
        readPoly c.B c.n (hi + ∑ i ∈ Finset.range len, coef (dig+i)*power i) := by
      refine eval_inj_slots hB ?_ ?_ ?_
      · intro j
        simp only [coeff_add, finsetSum_coeff, coeff_C_mul]
        calc
          _ ≤ 2^u + len*(2^c.u*2^u) := by
            apply Nat.add_le_add (hc j).le
            calc
              _ ≤ ∑ _i ∈ Finset.range len, 2^c.u*2^u := by
                apply Finset.sum_le_sum
                intro i hi
                have hil := Finset.mem_range.mp hi
                exact Nat.mul_le_mul (hrow i hil).1.le ((hrow' i hil).2 j).le
              _ = _ := by simp
          _ < _ := by simpa [add_mul,mul_assoc] using hbnd
      · intro i; simp only [readPoly_coeff]; split <;> simp [hB, Nat.mod_lt]
      · simp only [eval_add, eval_finsetSum, eval_mul, eval_C, readPoly_eval hhi, readPoly_eval hsum, add_left_cancel_iff]
        apply Finset.sum_congr rfl
        intro i hi
        rw [readPoly_eval (hrow' i (Finset.mem_range.mp hi)).1]
    rw [semAt, ← he]
    simp only [semAt, Polynomial.map_add, map_add, Polynomial.map_sum, map_sum,
      Polynomial.map_mul, Polynomial.map_C, Nat.coe_castRingHom, map_mul,
      AdjoinRoot.mk_C, map_natCast]
  next => simp at ok
private def hornerCode (c : PConfig) (f giant baby : ℕ) (table : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => some 0
  | count+1, off => do
    let prev ← hornerCode c f giant baby table count (off+baby)
    let hi ← (if prev = 0 then some 0 else mulChecked c prev giant)
    let raw ← linCode c baby off hi c.u (coefCode c f) table
    normChecked c c.n raw

private theorem hornerCode_sound {c : PConfig} {f giant baby count off r : ℕ} {table : ℕ → ℕ}
    {x : AdjoinRoot c.f} (hn : c.neg < c.B^c.n)
    (hg : semAt c c.n giant = x^baby) (ht : ∀ i < baby, semAt c c.n (table i) = x^i)
    (ok : hornerCode c f giant baby table count off = some r) :
    semAt c c.n r = ∑ i ∈ Finset.range (count*baby), (coefCode c f (off+i) : AdjoinRoot c.f)*x^i := by
  induction count generalizing off r with
  | zero =>
    simp only [hornerCode,Option.some.injEq] at ok
    subst r
    simp [semZero]
  | succ count ih =>
    simp only [hornerCode] at ok
    obtain ⟨prev,hprev,ok⟩ := unfoldOption ok
    obtain ⟨hi,hhi,ok⟩ := unfoldOption ok
    obtain ⟨raw,hraw,hr⟩ := unfoldOption ok
    have H := ih hprev
    have M : semAt c c.n hi = semAt c c.n prev * x^baby := by
      by_cases hp : prev=0
      · subst prev
        simp at hhi
        subst hi
        simp [semZero]
      · rw [if_neg hp] at hhi
        rw [← hg]
        exact (mulChecked_sound hn hhi).2.symm
    rw [← (normChecked_sound hr).2, linCode_sound hraw, M, H]
    rw [Nat.succ_mul, Nat.add_comm (count*baby), Finset.sum_range_add, Finset.sum_mul, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [ht i (Finset.mem_range.mp hi)]
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← pow_add, Nat.add_comm i, Nat.add_assoc]

private def compCode (c : PConfig) (baby f g : ℕ) : Option ℕ := do
  if baby = 0 then none else do
    let (giant, table) ← powTable c g baby
    hornerCode c f giant baby table ((c.n+baby-1)/baby) 0

private theorem compCode_sound {c : PConfig} {baby f g r : ℕ}
    (hn : c.neg < c.B^c.n) (hw : 0 < c.w) (hn' : 0 < c.n)
    (ok : compCode c baby f g = some r) :
    semAt c c.n r = (readPoly c.B c.n f).eval₂ (Nat.castRingHom _) (semAt c c.n g) := by
  have hb : 0 < baby := by
    by_contra! h
    have : baby = 0 := by omega
    subst baby
    simp [compCode] at ok
  simp only [compCode, if_neg (by omega : baby ≠ 0)] at ok
  obtain ⟨⟨giant,table⟩,hp,ok⟩ := unfoldOption ok
  obtain ⟨hg,ht⟩ := powTable_sound hn hw hn' hp
  rw [hornerCode_sound hn hg (fun i hi => ht i hi.le) ok]
  have he : c.n ≤ (c.n+baby-1)/baby*baby := by
    have hm := Nat.mod_lt (c.n+baby-1) hb
    have hr := Nat.mod_add_div' (c.n+baby-1) baby
    omega
  conv_rhs => rw [readPoly_sum c.B c.n f]
  simp only [Nat.zero_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    Nat.coe_castRingHom, coefCode_eq]
  symm
  apply Finset.sum_subset (Finset.range_mono he)
  intro i hi hin
  have h : ¬ i < c.n := fun hi => hin (Finset.mem_range.mpr hi)
  simp [readPoly_coeff,h]
private def frobCode (c : PConfig) (baby f1 : ℕ) : ℕ → ℕ → Option ℕ
  | 0, e => if e = 0 then some c.B else none
  | fuel+1, e => do
    if e = 0 then return c.B
    if e = 1 then return f1
    let h ← frobCode c baby f1 fuel (e/2)
    let even ← compCode c baby h h
    if e % 2 = 0 then return even
    compCode c baby f1 even

private theorem evalFrob {c : PConfig} [ExpChar (AdjoinRoot c.f) c.q] (a e : ℕ) :
    (readPoly c.B c.n a).eval₂ (Nat.castRingHom _) (AdjoinRoot.root c.f ^ c.q^e) =
      semAt c c.n a ^ c.q^e := by
  let r := AdjoinRoot.root c.f
  let f : ℕ →+* AdjoinRoot c.f := Nat.castRingHom _
  let F : AdjoinRoot c.f →+* AdjoinRoot c.f := iterateFrobenius (AdjoinRoot c.f) c.q e
  let g : ℕ[X] →+* AdjoinRoot c.f := (AdjoinRoot.mk c.f).comp (Polynomial.mapRingHom (Nat.castRingHom _))
  have he : eval₂RingHom f (r^c.q^e) = F.comp g := by
    apply Polynomial.ringHom_ext
    · intro k
      simp [g, f, map_natCast]
    · simp [g, r, F, iterateFrobenius_def]
  exact DFunLike.congr_fun he _

private theorem frobCode_sound {c : PConfig} {baby f1 fuel e b : ℕ}
    [ExpChar (AdjoinRoot c.f) c.q]
    (hn : c.neg < c.B^c.n) (hw : 0 < c.w) (hn' : 1 < c.n)
    (h1 : semAt c c.n f1 = AdjoinRoot.root c.f ^ c.q)
    (ok : frobCode c baby f1 fuel e = some b) :
    semAt c c.n b = AdjoinRoot.root c.f ^ c.q^e := by
  induction fuel generalizing e b with
  | zero =>
    by_cases hz : e = 0
    · subst e
      simp [frobCode] at ok
      simp [← ok, semX hw hn']
    · simp [frobCode,hz] at ok
  | succ fuel ih =>
    by_cases hz : e=0
    · subst e
      simp [frobCode] at ok
      simp [← ok, semX hw hn']
    by_cases ho : e=1
    · subst e
      simp [frobCode] at ok
      simpa only [← ok,pow_one] using h1
    simp only [frobCode,if_neg hz,if_neg ho] at ok
    obtain ⟨x,hx,ok⟩ := unfoldOption ok
    obtain ⟨y,hy,ok⟩ := unfoldOption ok
    have H := ih hx
    have Y := compCode_sound hn hw (by omega) hy
    rw [H, evalFrob, H, ← pow_mul, ← pow_add] at Y
    have he := Nat.mod_add_div e 2
    by_cases hm : e%2=0
    · rw [if_pos hm] at ok
      change some y = some b at ok
      cases ok
      have ee : e/2+e/2=e := by omega
      rwa [ee] at Y
    · rw [if_neg hm] at ok
      have B := compCode_sound hn hw (by omega) ok
      rw [Y, evalFrob, h1, ← pow_mul, ← pow_succ'] at B
      have ee : e/2+e/2+1=e := by omega
      rwa [ee] at B
private def invChecked (c : PConfig) (h b : ℕ) : Option ℕ := do
  let r ← mixChecked c h c.B (c.q-1)
  let d ← normChecked c c.n r
  mulChecked c b d

private theorem invChecked_sound {c : PConfig} {h b : ℕ}
    (hn : c.neg < c.B^c.n) (hw : 0 < c.w) (hn' : 1 < c.n) (hq : 0 < c.q)
    [CharP (AdjoinRoot c.f) c.q]
    (ok : invChecked c h b = some 1) :
    ∃ B : (ZMod c.q)[X], AdjoinRoot.mk c.f B * (semAt c c.n h - AdjoinRoot.root c.f) = 1 := by
  simp only [invChecked] at ok
  obtain ⟨r,hr,ok⟩ := unfoldOption ok
  obtain ⟨d,hd,ok⟩ := unfoldOption ok
  have er := mixChecked_sound hr
  have ed := (normChecked_sound hd).2
  have em := (mulChecked_sound hn ok).2
  have hz : ((c.q-1 : ℕ) : AdjoinRoot c.f) = -1 := by
    rw [Nat.cast_sub (by omega), CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  rw [← ed, er, hz, semX hw hn', neg_one_mul, ← sub_eq_add_neg, semOne hw (by omega)] at em
  exact ⟨(readPoly c.B c.n b).map (Nat.castRingHom (ZMod c.q)), em⟩
open Polynomial

private theorem rabin {K : Type*} [Field K] [Finite K] {f : K[X]} {n q : ℕ}
    (hm : f.Monic) (hn : f.natDegree = n) (hp : 0 < n) (hq : Nat.card K = q)
    (closes : AdjoinRoot.root f ^ q ^ n = AdjoinRoot.root f)
    (lifts : ∀ l : ℕ, l.Prime → l ∣ n → ∃ b : K[X],
      AdjoinRoot.mk f b * (AdjoinRoot.root f ^ q ^ (n / l) - AdjoinRoot.root f) = 1) :
    Irreducible f := by
  have hu : ¬ IsUnit f := by
    intro h
    have he := hm.eq_one_of_isUnit h
    simp [he] at hn
    omega
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hu hm.ne_zero
  have ht (d : ℕ) : AdjoinRoot.mk f (X ^ q ^ d - X) =
      AdjoinRoot.root f ^ q ^ d - AdjoinRoot.root f := by simp
  have hfdiv : f ∣ X ^ q ^ n - X := AdjoinRoot.mk_eq_zero.mp (by rw [ht,closes,sub_self])
  have hdvd : g.natDegree ∣ n := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    (by simpa only [hq] using hgf.trans hfdiv)
  have hdg := hg.natDegree_pos
  have hge : g.natDegree = n := by
    by_contra he
    obtain ⟨c,hc⟩ := hdvd
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact he hc.symm
    obtain ⟨l,hl,hlc⟩ := Nat.exists_prime_and_dvd hc1
    have hln : l ∣ n := by rw [hc]; exact dvd_mul_of_dvd_right hlc _
    have heq : n / l = g.natDegree * (c / l) := by
      calc n / l = (g.natDegree * (c / l) * l) / l := by rw [mul_assoc, Nat.div_mul_cancel hlc, hc]
           _ = _ := Nat.mul_div_cancel _ hl.pos
    have hd' : g.natDegree ∣ n / l := ⟨c/l,heq⟩
    have hv : g ∣ X ^ q ^ (n / l) - X := by
      simpa only [hq] using (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd' :
        g ∣ X ^ (Nat.card K) ^ (n / l) - X)
    obtain ⟨b,hb⟩ := lifts l hl hln
    have hf' : f ∣ b * (X ^ q ^ (n / l) - X) - 1 := by
      apply AdjoinRoot.mk_eq_mk.mp
      rw [map_mul, ht, hb, map_one]
    have hg' := hgf.trans hf'
    have hg'' : g ∣ b * (X ^ q ^ (n / l) - X) := dvd_mul_of_dvd_right hv _
    exact hg.not_isUnit (isUnit_iff_dvd_one.mpr (by simpa using dvd_sub hg'' hg'))
  have ha := Polynomial.associated_of_dvd_of_natDegree_le hgf hm.ne_zero (by rw [hge,hn])
  exact ha.irreducible_iff.mp hg
private def primeTable : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxHeartbeats 0 in
private theorem primeTableOK : (List.range 100).all (fun i =>
  decide (let p := primeTable[i]!
          p.Prime ∧ Nat.count Nat.Prime p = i)) = true := by decide +kernel

private theorem primeAt {i : ℕ} (hi : i < 100) : Nat.nth Nat.Prime i = primeTable[i]! := by
  have ha := List.all_eq_true.mp primeTableOK i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at ha
  calc Nat.nth Nat.Prime i = Nat.nth Nat.Prime (Nat.count Nat.Prime primeTable[i]!) := congrArg _ ha.2.symm
       _ = _ := Nat.nth_count ha.1

private def agree (c : PConfig) : Bool :=
  (List.range c.n).all fun j =>
    decide ((coefCode c c.neg j + primeTable[c.n-j-1]!) % c.q = 0)

private theorem configDegree {c : PConfig} [Nontrivial (ZMod c.q)] :
    c.f.degree = c.n := by
  have ht : ((readPoly c.B c.n c.neg).map (Nat.castRingHom (ZMod c.q))).degree < (c.n : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    simp only [coeff_map, readPoly_coeff, if_neg (not_lt_of_ge hi), map_zero]
  unfold PConfig.f
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

private theorem configMonic {c : PConfig} [Nontrivial (ZMod c.q)] : c.f.Monic := by
  have ht : ((readPoly c.B c.n c.neg).map (Nat.castRingHom (ZMod c.q))).degree < (c.n : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    simp only [coeff_map, readPoly_coeff, if_neg (not_lt_of_ge hi), map_zero]
  exact (monic_X_pow c.n).sub_of_left (by rwa [degree_X_pow])

private theorem f_transport {c : PConfig} (hn : c.n ≤ 100) (ok : agree c = true) :
    c.f = ((OMA.S_oeis_a224480.P c.n).map (Int.castRingHom (ZMod c.q))) := by
  classical
  ext j
  simp only [PConfig.f, OMA.S_oeis_a224480.P, coeff_sub, coeff_map, coeff_add, finsetSum_coeff,
    coeff_C_mul, coeff_X_pow, Int.coe_castRingHom, Nat.coe_castRingHom, Int.cast_add, Int.cast_sum,
    Int.cast_mul, Int.cast_one, Int.cast_zero, Int.cast_natCast, readPoly_coeff]
  by_cases hj : j < c.n
  · have hm : c.n-j ∈ Finset.Icc 1 c.n := by simp; omega
    have hi : c.n - j - 1 < 100 := by omega
    have hc := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at hc
    have ht : ((coefCode c c.neg j : ℕ) : ZMod c.q) + (primeTable[c.n-j-1]! : ZMod c.q) = 0 := by
      rw [← Nat.cast_add, ← ZMod.natCast_mod, hc, Nat.cast_zero]
    have he : c.n - (c.n - j) = j := by omega
    rw [if_pos hj, if_neg (ne_of_lt hj), zero_sub]
    rw [Finset.sum_eq_single (c.n-j)]
    · rw [he, if_pos rfl, if_neg (ne_of_lt hj), primeAt hi]
      simp only [Int.cast_zero, Int.cast_one, zero_add, mul_one]
      simpa only [coefCode_eq, readPoly_coeff, if_pos hj, add_comm] using neg_eq_of_add_eq_zero_right ht
    · intro i hi ne
      have hic := Finset.mem_Icc.mp hi
      have hne : c.n-i ≠ j := by omega
      simp [Ne.symm hne]
    · exact fun h => (h hm).elim
  · rw [if_neg hj, Nat.cast_zero, sub_zero, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hic := Finset.mem_Icc.mp hi
      have hne : c.n-i ≠ j := by omega
      simp [Ne.symm hne]

private theorem degreeOne : Irreducible ((OMA.S_oeis_a224480.P 1).map (Int.castRingHom (ZMod 2))) := by
  have h : OMA.S_oeis_a224480.P 1 = X + C 2 := by
    norm_num [OMA.S_oeis_a224480.P, Nat.nth_prime_zero_eq_two]
  rw [h, Polynomial.map_add, map_X, map_C]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [show (Int.castRingHom (ZMod 2)) 2 = 2 by simp, h2, C_0, add_zero]
  exact irreducible_X
private def FTable := ℕ → Option ℕ

private def frobNext (c : PConfig) (baby f1 e : ℕ) (T : FTable) : Option ℕ := do
  if e = 0 then return c.B
  if e = 1 then return f1
  let h ← T (e/2)
  let even ← compCode c baby h h
  if e%2=0 then return even
  compCode c baby f1 even

private def putF (T : FTable) (e b : ℕ) : FTable := fun j => if e=j then some b else T j

private def buildF (c : PConfig) (baby f1 : ℕ) : List ℕ → FTable → Option FTable
  | [], T => some T
  | e :: es, T => do
    let b ← frobNext c baby f1 e T
    buildF c baby f1 es (putF T e b)

private def KnownF (c : PConfig) (T : FTable) : Prop :=
  ∀ e b : ℕ, T e = some b → semAt c c.n b = AdjoinRoot.root c.f ^ c.q^e

private theorem frobNext_sound {c : PConfig} {baby f1 e b : ℕ} {T : FTable}
    [ExpChar (AdjoinRoot c.f) c.q]
    (hn : c.neg < c.B^c.n) (hw : 0 < c.w) (hn' : 1 < c.n)
    (h1 : semAt c c.n f1 = AdjoinRoot.root c.f ^ c.q) (known : KnownF c T)
    (ok : frobNext c baby f1 e T = some b) :
    semAt c c.n b = AdjoinRoot.root c.f ^ c.q^e := by
  by_cases hz : e=0
  · subst e
    simp [frobNext] at ok
    simp [← ok, semX hw hn']
  by_cases ho : e=1
  · subst e
    simp [frobNext] at ok
    simpa only [← ok,pow_one] using h1
  simp only [frobNext,if_neg hz,if_neg ho] at ok
  obtain ⟨x,hx,ok⟩ := unfoldOption ok
  obtain ⟨y,hy,ok⟩ := unfoldOption ok
  have H := known _ _ hx
  have Y := compCode_sound hn hw (by omega) hy
  rw [H, evalFrob, H, ← pow_mul, ← pow_add] at Y
  have he := Nat.mod_add_div e 2
  by_cases hm : e%2=0
  · rw [if_pos hm] at ok
    change some y = some b at ok
    cases ok
    have ee : e/2+e/2=e := by omega
    rwa [ee] at Y
  · rw [if_neg hm] at ok
    have B := compCode_sound hn hw (by omega) ok
    rw [Y, evalFrob, h1, ← pow_mul, ← pow_succ'] at B
    have ee : e/2+e/2+1=e := by omega
    rwa [ee] at B

private theorem buildF_sound {c : PConfig} {baby f1 : ℕ} {es : List ℕ} {T U : FTable}
    [ExpChar (AdjoinRoot c.f) c.q]
    (hn : c.neg < c.B^c.n) (hw : 0 < c.w) (hn' : 1 < c.n)
    (h1 : semAt c c.n f1 = AdjoinRoot.root c.f ^ c.q) (known : KnownF c T)
    (ok : buildF c baby f1 es T = some U) : KnownF c U := by
  induction es generalizing T with
  | nil =>
    change some T = some U at ok
    cases ok
    exact known
  | cons e es ih =>
    simp only [buildF] at ok
    obtain ⟨b,hb,ok⟩ := unfoldOption ok
    apply ih ?_ ok
    intro j v hj
    by_cases h : e=j
    · subst j
      change (if e = e then some b else T e) = some v at hj
      rw [if_pos rfl] at hj
      cases hj
      exact frobNext_sound hn hw hn' h1 known hb
    · exact known _ _ (by simpa only [putF, if_neg h] using hj)

private def zerF : FTable := fun _ => none

private theorem zerF_known (c : PConfig) : KnownF c zerF := by
  intro e b h
  simp [zerF] at h
private structure RabRow where
  c : PConfig
  baby : ℕ
  f1 : ℕ
  schedule : List ℕ
  lifts : List (ℕ × ℕ × ℕ)

private def liftOK (r : RabRow) (T : FTable) (z : ℕ × ℕ × ℕ) : Bool :=
  decide (T (r.c.n/z.1) = some z.2.2 ∧ invChecked r.c z.2.2 z.2.1 = some 1)

private def numericalOK (r : RabRow) : Bool :=
  match buildF r.c r.baby r.f1 r.schedule zerF with
  | none => false
  | some T => decide (T r.c.n = some r.c.B) && r.lifts.all (liftOK r T)

private def configOK (r : RabRow) (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 100 ∧ r.c.n = n ∧ r.c.q.Prime ∧ r.c.q ≤ (n+4)*(n+5)+1 ∧
          r.c.neg < r.c.B^r.c.n ∧ 0 < r.c.w) && agree r.c &&
  (List.range (n+1)).all (fun l =>
    if l.Prime ∧ l ∣ n then r.lifts.any (fun z => decide (l=z.1)) else true)

private def rowOK (r : RabRow) (n : ℕ) : Bool :=
  configOK r n &&
  decide (powChecked r.c 16 r.c.q r.c.B 1 = some r.f1) && numericalOK r

private theorem row_sound {r : RabRow} {n : ℕ} (ok : rowOK r n = true) :
    ∃ q : ℕ, q.Prime ∧ q ≤ (n+4)*(n+5)+1 ∧
    Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))) := by
  simp only [rowOK, configOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨hl,hu,hen,hq,hsize,hneg,hw,hagree,haveRows,h1,hnum⟩ := ok
  unfold numericalOK at hnum
  split at hnum <;> try contradiction
  rename_i T hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnum
  obtain ⟨hcl,hlifts⟩ := hnum
  let c := r.c
  letI : Fact c.q.Prime := ⟨hq⟩
  have hn : 1 < c.n := by change 1 < r.c.n; omega
  have deg : c.f.degree = c.n := configDegree
  have d0 : c.f.degree ≠ 0 := by rw [deg]; simpa using show c.n ≠ 0 by omega
  letI : Nontrivial (AdjoinRoot c.f) := AdjoinRoot.nontrivial c.f d0
  letI : CharP (AdjoinRoot c.f) c.q :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of c.f) c.q hq.ne_zero
  letI : ExpChar (AdjoinRoot c.f) c.q := ExpChar.prime hq
  have xq : semAt c c.n r.f1 = AdjoinRoot.root c.f ^ c.q := by
    have H := powChecked_sound hneg h1
    rwa [semX hw hn, semOne hw (by omega : 0 < c.n), one_mul, eq_comm] at H
  have known := buildF_sound hneg hw hn xq (zerF_known c) hT
  have hclosed : AdjoinRoot.root c.f ^ c.q ^ c.n = AdjoinRoot.root c.f := by
    have H := known _ _ hcl
    rwa [semX hw hn, eq_comm] at H
  have hn100 : c.n ≤ 100 := by change r.c.n ≤ 100; omega
  have htrans := f_transport hn100 hagree
  refine ⟨c.q,hq,hsize,?_⟩
  rw [← hen,← htrans]
  have card : Nat.card (ZMod c.q) = c.q := by rw [Nat.card_eq_fintype_card, ZMod.card]
  refine rabin configMonic (natDegree_eq_of_degree_eq_some deg) (by omega : 0 < c.n) card hclosed ?_
  intro l hp hd
  have le : l ≤ n := Nat.le_of_dvd (by omega) (hen ▸ hd)
  have hr := List.all_eq_true.mp haveRows l (List.mem_range.mpr (by omega))
  rw [if_pos ⟨hp, hen ▸ hd⟩] at hr
  obtain ⟨z,hz,he⟩ := List.any_eq_true.mp hr
  simp only [decide_eq_true_eq] at he
  have H := List.all_eq_true.mp hlifts z hz
  simp only [liftOK, decide_eq_true_eq] at H
  rw [← he] at H
  obtain ⟨b,hb⟩ := invChecked_sound hneg hw hn hq.pos H.2
  rw [known _ _ H.1] at hb
  exact ⟨b,hb⟩

/- Witness primes and inverse words from independent polynomial arithmetic.
   The Lean kernel checks the Frobenius and inverse identities, then applies Rabin.
   Packed replayer and witness search developed with the Dec 2 Sol lane. -/
private def spread (u w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => (a &&& (2^u-1)) + (spread u w k (a >>> u) <<< w)

private def mkCfg (q n w k m b s t u neg : ℕ) : PConfig :=
  ⟨q,n,w,k,m,((2^(w*(2*n))-1)/(2^w-1))*(2^s-1),spread u w n neg,spread u w n b,s,t,u⟩

private def mkRow (c : PConfig) (baby f1 : ℕ) (sched : List ℕ)
    (lifts : List (ℕ × ℕ × ℕ)) : RabRow :=
  ⟨c,baby,spread c.u c.w c.n f1,sched,
    lifts.map (fun x => (x.1,spread c.u c.w c.n x.2.1,spread c.u c.w c.n x.2.2))⟩

private def rows : ℕ → Option RabRow
  | 2 => some (mkRow (mkCfg 5 2 34 18 52429 11 13 3 3 26) 2 35 [1, 2] [(2, 36, 35)])
  | 3 => some (mkRow (mkCfg 2 3 28 14 8192 5 11 1 1 3) 2 4 [1, 3] [(3, 3, 4)])
  | 4 => some (mkRow (mkCfg 5 4 38 20 209716 716 15 3 3 1667) 3 604 [1, 2, 4] [(2, 1553, 1184)])
  | 5 => some (mkRow (mkCfg 2 5 30 15 16384 22 12 1 1 15) 3 4 [1, 2, 5] [(5, 13, 4)])
  | 6 => some (mkRow (mkCfg 59 6 65 35 582368447 2030543032 27 6 6 62157179950) 3 5217844707 [1, 2, 3, 6] [(2, 58429176716, 13614943401), (3, 60689106753, 21005234521)])
  | 7 => some (mkRow (mkCfg 2 7 32 16 32768 91 13 1 1 63) 3 4 [1, 3, 7] [(7, 53, 4)])
  | 8 => some (mkRow (mkCfg 43 8 65 35 799063683 7217324130785 27 6 6 183110100706968) 3 75694545307522 [1, 2, 4, 8] [(2, 102213082780691, 103381040666402)])
  | 9 => some (mkRow (mkCfg 13 9 53 28 20648882 7277291312 22 4 4 50069637491) 4 43365061046 [1, 2, 3, 4, 9] [(3, 52286599224, 43813979458)])
  | 10 => some (mkRow (mkCfg 3 10 39 20 349526 354404 16 2 2 288357) 4 64 [1, 2, 5, 10] [(2, 567378, 528658), (5, 65690, 262144)])
  | 11 => some (mkRow (mkCfg 5 11 44 23 1677722 1502159073 18 3 3 3497079436) 4 32768 [1, 2, 5, 11] [(11, 3362534555, 32768)])
  | 12 => some (mkRow (mkCfg 67 12 72 39 8205310656 227868163379334470143266 30 7 7 9898656352381126507598366) 4 4234065133322241892520323 [1, 2, 3, 4, 6, 12] [(2, 6977703120954950863592609, 7008556809141763829090749), (3, 8537421731965854172666788, 7751030770936727988209677)])
  | 13 => some (mkRow (mkCfg 2 13 36 18 131072 5851 15 1 1 4095) 4 4 [1, 3, 6, 13] [(13, 3413, 4)])
  | 14 => some (mkRow (mkCfg 5 14 46 24 3355444 769105445528 19 3 3 1790504671458) 4 32768 [1, 2, 3, 7, 14] [(2, 156941498123, 242990723794), (7, 2407329182816, 1730371258052)])
  | 15 => some (mkRow (mkCfg 2 15 36 18 131072 23405 15 1 1 16383) 4 4 [1, 2, 3, 5, 7, 15] [(3, 16701, 14042), (5, 28767, 256)])
  | 16 => some (mkRow (mkCfg 109 16 78 42 40349050561 74479038094749213889756987345177 33 7 7 4374287875506147690083538722398008) 5 2326647012567741284583417829736538 [1, 2, 4, 8, 16] [(2, 2221711668845667220415124241555608, 794255079806361453566096629547317)])
  | 17 => some (mkRow (mkCfg 43 17 69 37 3196254732 130015753064065417482751088039 29 6 6 3298618325246706015793154521179) 5 2342322275808407596069489325865 [1, 2, 4, 8, 17] [(17, 268005341240406211557296818274, 2342322275808407596069489325865)])
  | 18 => some (mkRow (mkCfg 157 18 83 45 224104280821 139858192083579725237995629752493352247668 35 8 8 13555010628401234993940393217430731618804320) 5 12731467274702381982016782471111615569033604 [1, 2, 3, 4, 6, 9, 18] [(2, 5082798101717741577306595274570389056033576, 3677269618129838631386673246500877551105678), (3, 6550845427614709639878577219339907309703487, 10319577993589810121272839906144527109138442)])
  | 19 => some (mkRow (mkCfg 17 19 60 32 252645136 1820040707459655860505395264 25 5 5 19125591487298736576314975457) 5 38685626227668133590597632 [1, 2, 4, 9, 19] [(19, 313263250121955906769388048, 38685626227668133590597632)])
  | 20 => some (mkRow (mkCfg 3 20 43 22 1398102 371620091561 18 2 2 302364910953) 5 64 [1, 2, 4, 5, 10, 20] [(2, 555412112725, 722000300169), (5, 714417408022, 727229698698)])
  | 21 => some (mkRow (mkCfg 131 21 81 44 134291496523 2197995072960292594900925293691785862087518131813 34 8 8 189267282771161725440238918147262193411298422701114) 5 121664956110503171374058706720478754771381714554154 [1, 2, 3, 5, 7, 10, 21] [(3, 96935345968829388787952354521682548962924827983642, 62971069045028258783921274192776142159208955446812), (7, 76512148508734145051183269369703704741272684464721, 185726770452688806870890643392158779451711032276576)])
  | 22 => some (mkRow (mkCfg 71 22 76 41 30972158529 274594770916678384613044765648068364856477317 32 7 7 12405513677739667070227713857405331097251750591) 5 11076525044441332417489585822026651210795451666 [1, 2, 5, 11, 22] [(2, 1282461644417536610360794542974074597388700701, 4127157393385602670562528110983165628322958139), (11, 3070635108726262938576530364908035342687292046, 11456173165349563854539311913586820327610075678)])
  | 23 => some (mkRow (mkCfg 2 23 40 20 524288 5991862 17 1 1 4194303) 5 4 [1, 2, 5, 11, 23] [(23, 3495253, 4)])
  | 24 => some (mkRow (mkCfg 5 24 50 26 13421773 825820683929877813322 21 3 3 1922539751812273128529) 5 32768 [1, 2, 3, 4, 6, 8, 12, 24] [(2, 1259321373479681471650, 1277479887996667610764), (3, 898576227059772836004, 2068975185870031163914)])
  | 25 => some (mkRow (mkCfg 137 25 83 45 256820234226 9587438771957485339666368289389650942114778380848740403264 35 8 8 850707096628664810352568228629880564462805237545499907993640) 6 132019036584452860619132768340097252206579088409101629157909 [1, 2, 3, 5, 6, 12, 25] [(5, 197220237965138812956059047513336504030197923245906405899559, 195285731411591475281399332118621840722161629519329832536594)])
  | 26 => some (mkRow (mkCfg 293 26 90 49 1921330899049 84566093206412038722833165075979490952441359937921678334934447108362 38 9 9 15721288878147385435213516280999492131862810289285222715437064645609664) 6 14078394878252001799480397454321771464155320160820523630879883352484372 [1, 2, 3, 6, 13, 26] [(2, 4656920665792087842819256821710720193661070956800459005473316958383851, 14476347383909889097873966785408367729169803227581354392753010287641889), (13, 15592015708001809269622636821664949149934003824699392029683000314836656, 15270848569733305232580479571881769689991603924672904333285919146487524)])
  | 27 => some (mkRow (mkCfg 13 27 59 31 165191050 34366036579350047452546782841699 25 4 4 236447177900033990896267714635569) 6 4503599627370496 [1, 2, 3, 4, 6, 9, 13, 27] [(3, 164136964033071056850862914816603, 8141219658754100020145476610099)])
  | 28 => some (mkRow (mkCfg 47 28 73 39 11696932211 9958933923390642413058111743545137949224240525911 31 6 6 267150273386996722139670380419291460581131061201314) 6 126022366367249547367080473052860958085005938013775 [1, 2, 3, 4, 7, 14, 28] [(2, 165642720832562109677002371202429748531952658572107, 19790316050584037758997831661431379865434500145410), (7, 25238633399567157542166344505407575460830478756197, 164432596365724582656539705388026568617423177919214)])
  | 29 => some (mkRow (mkCfg 509 29 96 52 8847936399550 14403392270679295992353084459582356447579729798429075934470066193816280060673 41 9 9 3676327965666649166418490149304943045131254534681608582712225008424802569627024) 6 3153674889549823223850624566081962534902064534102011056445080945392038138969607 [1, 3, 7, 14, 29] [(29, 3135811075853252403231279633173656137492004678148891310570610318771218168963065, 3153674889549823223850624566081962534902064534102011056445080945392038138969607)])
  | 30 => some (mkRow (mkCfg 97 30 80 43 90681371363 22398072238837289683837601650383294223525683937188341145626175 34 7 7 1230786417165451367880349965470173471397394933308360996932676305) 6 1056418204346157877739737922992554234972800482996461403089249351 [1, 2, 3, 5, 6, 7, 10, 15, 30] [(2, 260452699559354763124745683591130286869135571635177187913476171, 951759644342842752191663267725146919071810964350365701258239926), (3, 437824065648166383028569626841591075338599414076329068990212122, 715258212884469617185375538757996418248871164045480447066789154), (5, 85505589387839305076001882551133114567246477872997733092791372, 767450610308946237661471871430601397149232437282018844348894006)])
  | 31 => some (mkRow (mkCfg 137 31 85 46 513640468451 2698624105051573546927161563809055676644626413914238009659458330938661180 36 8 8 239452760211143210867774113157872871850230959549673204403646849496720873482) 6 23019440888946079003341869892470761960781104300843837447621494343626944295 [1, 3, 7, 15, 31] [(31, 47905165574389571817270887675691630444002600890443079142412538551032162855, 23019440888946079003341869892470761960781104300843837447621494343626944295)])
  | 32 => some (mkRow (mkCfg 79 32 78 42 55671474825 337349125613682240104184598207871512660230740246565042065734967814 33 7 7 16344109855620554295572076892795972926040520165966205304222645964699) 6 885720868033268629009755789937434230484529557108105743959127646770 [1, 2, 4, 8, 16, 32] [(2, 11900681607812637767425656582645181272932813644148898268321538933168, 11586699378464219978700429299473116180898244455709834710633078269331)])
  | 33 => some (mkRow (mkCfg 877 33 103 56 82163733224548 3961175050378749780645556382317267140505615179316524994986749014138592863027727757252021568246869 44 10 10 1870813532768492473475511214920277387024032649306207455791855007066283365162403795002242632130472676) 6 1437804571407061752230414735835594875186451638154276818636994437785771913343215139251690020900862190 [1, 2, 3, 4, 5, 8, 11, 16, 33] [(3, 618632515102157307953661745474167764056955161016979680098272726010454252518631758222827116640622205, 1615767471510158565903481172807907463627286891594988870787674941069449981757234558485344027491372622), (11, 1156243419304671875059047258567547118589209093834499478490813622162864472653338795381659747191866172, 245806947771220028341058823460764782294309240503925032912472795214780959868857606780084495277730212)])
  | 34 => some (mkRow (mkCfg 313 34 94 51 7194248606024 409298586816282892134486498685393249340248308047813155467022160033121186075356216171573911 40 9 9 79344243535944875828761204477978855788558900173046717180116570753434974801473704476666323118) 6 13327345952161963605122087333162043452832957998168717592135189840611159474242262980719434819 [1, 2, 4, 8, 17, 34] [(2, 68872332010017254703914149926586771516183744221425851544455792088219583703429735709197552262, 21171086167252105042130876758536995008331936107847806498050471796872221104441783620941235277), (17, 74396117958695633821544711653628489385579189348565712839526926198121803202315253113744683038, 45081618374807875805341035617505756803693893049183068053821721381602926510059062486229186117)])
  | 35 => some (mkRow (mkCfg 13 35 61 32 330382100 147601003201448162744736544215113990361201 26 4 4 1015532896312139948187831562820432236365383) 6 4503599627370496 [1, 2, 3, 4, 5, 7, 8, 17, 35] [(5, 885333862365789551672240783617986379953255, 264315094373431036351541770783712277268553), (7, 1070955805035821547294513007200613864879177, 366688042708241413631551919935953574732700)])
  | 36 => some (mkRow (mkCfg 41 36 73 39 13408678388 2648886970092849011659434054893705213653361268455455085691146384 31 6 6 65166374916178172741602822280472153122868031677270785443272430541) 7 11627065191683515902269485803269392364412304957837338261579728258 [1, 2, 3, 4, 6, 9, 12, 18, 36] [(2, 34768297801083902906697082992367881127292390946881175034003877969, 33491131874877074812130470937382347058411846218804322583553062937), (3, 23099527345102757433891342932325506623657790918528755642211881230, 54494925350876546369952771665155920581684691972442308399810033191)])
  | 37 => some (mkRow (mkCfg 2 37 42 21 1048576 98170681051 18 1 1 68719476735) 7 4 [1, 2, 4, 9, 18, 37] [(37, 57266230613, 4)])
  | 38 => some (mkRow (mkCfg 151 38 87 47 932036346725 201418991773836048620363409752637478736079005667555671540822567197821747327020347084321653 37 8 8 19043786095179095565443263797497701184904684097293985897527337822481160401700340970651947403) 7 8587383561254994968888799863003461729600842925552313858852511296272206882229300965533310592 [1, 2, 4, 9, 19, 38] [(2, 18905864047034647321159895243537403620843964635996858781037390034826705181290340816575356187, 6643378028595302152990981176943583672438214808235930746888113484222931579194266759059310383), (19, 4657955333967824603429163896903751601012762196362623814080241817102530468685596109484888214, 4019545475256713628449084763995483775418136296448027225595190474006112631176937625739616069)])
  | 39 => some (mkRow (mkCfg 389 39 96 52 11577376934115 15730767287633838475936493044911684840397398226485707437748499117357983463250632297056472112559015247538 41 9 9 3473892240181440698537498267427341466232380982999952100616711919251914495990604606654464096234589120480478) 7 800544305915655346449720376831651715895019603091260189143924399978126957698947085810450813845779574857967 [1, 2, 3, 4, 6, 9, 13, 19, 39] [(3, 1291188724723212015663520237204612854245903332881379436751194419629656164031008784754641092633138591731537, 731981174331497058918501031314060937157877913458360431545772213924775463113047980092991306866513587783758), (13, 3378647980663325484058272699809728807396708335240931474963182907473832678980572225873820889330833295321442, 525941372983635795972405483806124642688453083519726250554218101179850161117984372005648327264313869148845)])
  | 40 => some (mkRow (mkCfg 397 40 96 52 11344079665921 8125824956425598598692297463848830605305305058658340593222412167875268503381354635794557833002924517409632 41 9 9 1815400616918476240044772194672925437793181529815088115370273778140850421948983819952896951884787026210966752) 7 1101527480766630631677197824461157912599145689494075513070740065074298014479497014991375852622712881848287244 [1, 2, 4, 5, 8, 10, 20, 40] [(2, 52285617149537609476474597741266264876229496858961268240949745462540098945901228240115198953847432640001554, 1673040786578678732552159719045237455877620353770442378185106577212090083927054542515646683745602495274919737), (5, 245182259538092899771213035245365573516112638201464671283676119203744591898929395046747014521100878977623183, 299457442452677415731730419103337426254225111628642066254824856676960203397833445283736913916870128918242156)])
  | 41 => some (mkRow (mkCfg 277 41 94 51 8129241204640 3609980610083583546112052270611512883188606806770865780745620702147990216890615488537521565048733724944453681 40 9 9 647108489080216168520282095831565481758794000398540040986887498691992280024099788680052189539648552108308353122) 7 583342883506286398488494035232789041924548389720338977302760245114704141598591288750858631739121145298157402702 [1, 2, 5, 10, 20, 41] [(41, 388326371657705959977686622113794831020074221252083980360477552722626658965705237715980704507392473915587375825, 583342883506286398488494035232789041924548389720338977302760245114704141598591288750858631739121145298157402702)])
  | 42 => some (mkRow (mkCfg 7 42 56 29 76695845 17577247078409663671374895938765350822 24 3 3 58826627868381580791228509010590061209) 7 2097152 [1, 2, 3, 5, 6, 7, 10, 14, 21, 42] [(2, 7007912993819817347831054191648847361, 69385871894584335028401688450466627714), (3, 35440286787222140293936570174851125461, 16642481493098446111430534651129103523), (7, 15691966502017203368143834824718692630, 45978834050505164355077104959252209946)])
  | 43 => some (mkRow (mkCfg 433 43 98 53 20801845853906 1133918265795360420909803768579182503116047390370555573487713960218723131521657920571511955318786005416339394963747 42 9 9 265865947747941858624855276001644911491154818138206538902900041874919222631992837788567484317727373135322012576250098) 7 217147876067816760767935547038514414152981309003561868663435884885847512530160500877073497810848033895232875734312199 [1, 2, 5, 10, 21, 43] [(43, 45611813663838275762936311244052220653602264095142926333622379162923138979436347145876017798845369800261193035718555, 217147876067816760767935547038514414152981309003561868663435884885847512530160500877073497810848033895232875734312199)])
  | 44 => some (mkRow (mkCfg 83 44 82 44 211954048728 6652603610531576340813270782838350282542854924070034121271820235525705400403258104024928839 35 7 7 332565667486773478059134382139825717370906449787189125657368407649804287365737258319170575672) 7 99214753056881203562560369258924059373062518973961191794556678690974100752760847279218234497 [1, 2, 4, 5, 11, 22, 44] [(2, 262527029153208853784248585972034880818205699640471620997868665940546215265900952851103270298, 269079804929978378966032088445555558589883574998418702668557840786251776459426450737197777052), (11, 191934200647524567489126171195995155842677284299260054623671450836444230677825439153189651595, 57169338361269971013341251446058040542990880514773977303326399005761224652904443286357334473)])
  | 45 => some (mkRow (mkCfg 107 45 84 45 328825907373 949316957255206671935169055061869308660243097099921748442817133561352911774147947499038002149 36 7 7 55182502107131277331697281855843865728610107397686146607957634957461514795154934339885204884113) 7 46720768971001126484935984631606449794399677144201359690830033889268696628422705948061403349826 [1, 2, 3, 4, 5, 7, 9, 11, 15, 22, 45] [(3, 48519828839808642706565801259430354005803973628075659856812120820919978845014481384531302786191, 7866344077216785114327409760651468689197617279150343488719417176763877609624248467182343559005), (5, 45175335117434647256231645844193246396032635570515247454682969292731926922338160432984097754307, 4360188119688969849898195940055241929792403480466067727052412449165117041048875830631813275955)])
  | 46 => some (mkRow (mkCfg 179 46 89 48 1572485903412 3972400357440558427537253189834947613488549093931067517666292798751877970774607712355375967466698956632534879 38 8 8 417312919795464154301823166819736923783786084409317018525393283386104115699451466229731080942981509348560576927) 7 139977858893380996212286902563783777081602047892731689799983351167454717073586460038425689502346283551328743974 [1, 2, 5, 11, 23, 46] [(2, 372247871360820487514963722215282855013524845456179770055943364319384915683818040428810277256360031172837647444, 195967900493583835207913953951288273480333952297030418024431314033565255903001370631263776962917854632935314754), (23, 128028090349796932957153026739173657969371549704172177041863458541214446468912089118926037590137047414972829549, 220995400694373021172326722946518865080554425908588064029256228315730161639192326226671434553897649100593922850)])
  | 47 => some (mkRow (mkCfg 2 47 44 22 2097152 100526777396662 19 1 1 70368744177663) 7 4 [1, 2, 5, 11, 23, 47] [(47, 58640620148053, 4)])
  | 48 => some (mkRow (mkCfg 283 48 94 51 7956889801008 33550040672995721891488625340894259197349813051757135091315551132455219194626970084277253360830534495321343085826922538941658338 40 9 9 6098745577159953797620359461808297274647007655074731072460362684910802046688862712413285588108761102783765104078793615742080159804) 7 5355132390971717053652233389268007011100144974552537421255918903507593389778369417541535397387348634968693604835345630614108261378 [1, 2, 3, 4, 6, 8, 12, 16, 24, 48] [(2, 4256022721483989842306579699769150370425187950827230793506675493500679926471763914467669443568915918666209791684983810943452717179, 502288198163456072639738639774021545005247603923151499701848377225915251205130225036651655077003231481079402138589907715468318860), (3, 2215153031918221129195286031041610423869414294552656632921076673954331015685687847852479400949351861123144132861029344490907368448, 227077892364465301924193461931908470612706350593782944737157317130679511964360580622757080273670386823743342340184568735830478046)])
  | 49 => some (mkRow (mkCfg 79 49 82 44 222685899297 224206951059634335992596668358532953764596195761623477714738833904820315731787224888626556890277503282 35 7 7 10862524193137500060626016251868371855368930430872404375883872972338896335908728536642410160838993676042) 8 855552053315143074044066248645090386240619492848326132237031400211272409476925815267171222399124477488 [1, 3, 6, 7, 12, 24, 49] [(7, 9323797047818041728072671851882308462861092202675688524792821459798910248237717707178482699634026349774, 3606319225374160811952608269494295843260829118514056822897510326175074900254963266606676837308760590)])
  | 50 => some (mkRow (mkCfg 67 50 80 43 131284970481 27018578645363961158591783172339409468519689819407621104848150410098273353085595263711650773656167567502 34 7 7 1173694566076868841308713932651552831427816260262927260779574247999408646142617678050282658826565173597351) 8 1042390142597286346698544208119373225151511186793684805151531986075855504036422289533317465137566928540824 [1, 2, 3, 5, 6, 10, 12, 25, 50] [(2, 3517179287483731191074242572561543693714857184905742583148747998674323802708179966838446236252647358905, 1112245533039358816014795402107245872423862072145577813729590977857642181829177247402277162069840878034056), (5, 545126610935787226327139784544309745308196512328900753238963100177565592383294884229451384099029014944169, 579031280342032570725718778003474897723936147388141575565710256310845082109659882896698920391709442478855)])
  | 51 => some (mkRow (mkCfg 571 51 101 55 63097718071741 5092300990677276758152190116006430516881402319337162445241874820954030183363870752496587812275342286361106252112617824492607511868057454237767502972953 43 10 10 1864376733376470980282090281598584085643543994523161693577942057876565565086456747427194195219662497240337411818545029609699875959400981039971271824464210) 8 1041505583251403442300492389097685952708067435882815356197178831962985628630493978311432906036457528379998394136510916262802345354259655508302533438427559 [1, 2, 3, 4, 6, 8, 12, 17, 25, 51] [(3, 1005110148711361804642109083879807317366597547979081231292096761486243499326930521322815234810428217315680978047227870318784930131975462363309516707103903, 1372564716249912659391819600769777635490759167639954342691598344697026114878223494560098487368681616723684269710845008128305544479902145993422416172352023), (17, 1638489002767599751251273308843940373404953594627118291853088250869088958417106491651244753870650526130227389947144552988936150559750076184519289521587531, 1383181754449203093913478629110790636568426682712348708927161825929129553581106303519670627590320262607559707583493669525477489720444239481375609472992591)])
  | 52 => some (mkRow (mkCfg 11 52 61 32 390451573 40337647384431894080698566718282951601588518388694943302915127 26 4 4 244882521591500658844005774651581670528725158697027424159810195) 8 17592186044416 [1, 2, 3, 4, 6, 13, 26, 52] [(2, 141819125132202535752964531832561277359358439894745673816834448, 145461720689863467318213041396425210788036709845150470762732200), (13, 103480623441445470878596965113860057910437003952618504032760997, 239579713324021551443009615569310204476554585732068265936897348)])
  | 53 => some (mkRow (mkCfg 463 53 100 54 38907988141430 1448379964079316692962701391136047768102498040440514407927594406211418809923138273035627849227800457553268674059879110647498967554929355053832 43 9 9 352035215427295547662779513934547419543452770287574747431294513539855908758473018822778506270807581446884190232199636734641328131775895996842206) 8 113477565253915963693508701062606413952009067932552453161535510903788416043221913375081886840898886677321931109448202319511910471237765395729121 [1, 3, 6, 13, 26, 53] [(53, 318304250673882222745840976443102937774211652208491406937620146111067403698186628221345878156263084533156391716982737917303107827623752705712952, 113477565253915963693508701062606413952009067932552453161535510903788416043221913375081886840898886677321931109448202319511910471237765395729121)])
  | 54 => some (mkRow (mkCfg 43 54 75 40 25570037856 876304442124157758969776719529322775157083132292963076916853339166101814020038590748304968552603 32 6 6 22232643530984239247602880644335760341174700709627391150242245879251192056483338918215036055139399) 8 463168356949264781694283940034751631413079938662562256157830336031652518559744 [1, 2, 3, 4, 6, 9, 13, 18, 27, 54] [(2, 9308477000426967013431339573844909680972294002410203009878923235495189624558797704306086727553819, 19759007282451083614868719997962869570009465020613958803338645749643404713684554886913453143759380), (3, 15035479067728589432820165956180141611276162051732917066876190933573647520939067188687929350590988, 19563060137890894120227920800621678202760582949294343041490106236343151207261398041232072848460458)])
  | 55 => some (mkRow (mkCfg 53 55 77 41 41491004822 61424755907137822885038396564098364712941834885530193115933803413190240692579162290707221206288861 33 6 6 1770071840710453522064441780448222973088154637531689201687443555496089781138612788788426222439334792) 8 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144 [1, 2, 3, 5, 6, 11, 13, 27, 55] [(5, 1647945297987675357047365712757108027879456246172269851263333441672395710805385355678107952418458703, 867993359020319277525298446821800224449922186398598679348574599735320976779092246500942107564930219), (11, 351958824776253308235772568880363908310778274208035921980881001386313788806035989065302659302365701, 786328324627558795023498451756176263222696368252976371303906557206085052002402597761349730238214762)])
  | 56 => some (mkRow (mkCfg 557 56 101 55 64683657125609 5683033328465634560394024132837128037339989638842211857399112425591745158358600624272179249003606377129152391253967056257433812709437423961813267360096850959544064402 43 10 10 2047454010811798240784138653706456366345719417179832908813958118992915880672823511307364408029949751458849999216355127246630615580961055643901526036399076827583807271206) 8 1625897284329475094414092685618025337400183783406556305626052586030133365520245479958383699821244321276067153760460225891777443521608434710759452708676778307567973767515 [1, 2, 3, 4, 7, 8, 14, 28, 56] [(2, 513230217083146591162606211559668690895746239898346673868150815929448847239055328033163959401532455949831353788505515921931657416495549981778279000283767878404881610176, 1903264835281942280403189091044462006752189638758509947869559418140942921091243187577638421632555334621033875617216322480200012360764492427227108356068975630053926249715), (7, 1164629657101461550869814861923299944922414958722223201096964388648363575009274082898096284867672340905080123199106828323369432538148098078404967278327178490015837898868, 287535155148845718097311335513095676522331824739618989508747410904035509177478209557864800647702690050628833200235009994877594381538580610290293616746229285482549771783)])
  | 57 => some (mkRow (mkCfg 547 57 101 55 65866173709258 5782570991396114385654983447729083999783402306468381645110238622054797051270139931447598515925679377050543061014225815249416399042618392858562864461037677866675328116776 43 10 10 2058816391694768609269748285491872830923950922393454519361981527813051637544166188339873179564780739257670183987073533221592124952547884540882602459185977440275760182227222) 8 1736941707601092046447329888437310498019525015918951416504727572746916187837791645342066256261016215729304508065943541031350008847775917788904925144270001401623652608778730 [1, 2, 3, 4, 7, 9, 14, 19, 28, 57] [(3, 491032182841482209822817139394529451814031250895416533859344813729382598066404174950364347218613691473815440415031605045832424870633323130858955943818731542351540268841435, 1604022717764723860252194444469318400635426665378714735950555202231738722773111509696998665701966126135673977875250014744528244552608986828124132617291079829875751916097970), (19, 891421917003779054118834102072704708677575199511289750749899504528011997646632205015228211868492430937150273882933733645014363136272574453235924911733030751164947602890001, 1822986900158748718955043191989772085690514748333906807990443314694659057819813081479134156805240875128404251744327829509957049512894053869446769098672262074213279202806295)])
  | 58 => some (mkRow (mkCfg 73 58 82 44 240988849924 2007418947190681898900333574397747117781755718978850829448615866933448809452614125255607051513236514767999522140913982110 35 7 7 92381354229765952100109973667842960713827786592398983708893387419068209064622221016768256387612998519816610191242147875733) 8 45265375205239534095058530628078459565030325449499392350921239958664684947195287748992929538342586911461189539413226822307 [1, 2, 3, 7, 14, 29, 58] [(2, 58244160342535886203812141109692261716707526691732041241614951911462443439238824710265329407942005003724262687222333491752, 52012643094566238145057888085672428059234904505607621633170318830689820685986705927054718967179645196754628827478021608507), (29, 42701871558256562594933838005346994460195719592546381535203948573697006927853891206335248965255241539597907533837189237177, 62390810645540718814325480431766970499263771891139714715605765071093439168220105227088000131615552166770436866978876433293)])
  | 59 => some (mkRow (mkCfg 97 59 84 45 362725485452 287938515189190224156420923521269055661974122528790003058903928740213151753100513793267025183673142164804298738884162657286 36 7 7 15822380144803041270350068413493097070489758163046579872130411505733528911444932212678403515111928576549256082012509273688590) 8 10646166016974751920807028038614189545046933266936279340529097894730125834531305268153154014425951762119697977398702410712746 [1, 3, 7, 14, 29, 59] [(59, 7527870023044768816108091785787246613605364804151682920880283104059782677313160961599400869000915315335704211153315302959030, 10646166016974751920807028038614189545046933266936279340529097894730125834531305268153154014425951762119697977398702410712746)])
  | 60 => some (mkRow (mkCfg 127 60 86 46 554084599825 41814352336021619267570395150142107419558984788609019233280480917075819490014702537532301189720823374317039684636522837248897 37 7 7 2664875347077669186850567442368588120881857292449890339706742711260243461716365732584495575411784863381261015394338505022485604) 8 1222166667348758959359167925126848228871148505033919548834586582410076959142708029071903112665646523875521939597371701147582707 [1, 2, 3, 5, 6, 7, 10, 12, 15, 20, 30, 60] [(2, 2441543635047068929163438172691075578204517668319981455402276674839865932737740712544676003629377175249378907769001804442872629, 1585471636564195637453413662744842956514616824870144025695384109510885841568373758982692045716189997428493726725913824305259536), (3, 1935586248556197579583607103079608944211508674850766366361937709448818085727210632099441578733040046404708129192642485631165096, 1351303362826415954845997557674533468982223156068448491622974314903055382103797793579294615439113678900637463960061482305785086), (5, 1611203495853878656961462998662860720549202141501762461287251068182674476204011481413518552698396173327013860334686801209510675, 2120301308484842369542227406640481880328700081588269967702320772179768711729266655700298533220898299729901846327920131844900359)])
  | 61 => some (mkRow (mkCfg 97 61 84 45 362725485452 4717584632859692632578800410972472207965784023511695410117081968479652278322798817988886940609300761228153630537878120976979892 36 7 7 259233876292453028173415520886670902402904197743355164624984662109938137685113769372522963191593837798183011647692951940113859848) 8 160269965096776180429764803937474567048294188689493925931073749955687011398498574829726212763809307548916253159309325122980106195 [1, 3, 7, 15, 30, 61] [(61, 166929720941816391832341440212594400942584280577620346815284797827446372981919688178106908211854465059312899220823422269994107055, 160269965096776180429764803937474567048294188689493925931073749955687011398498574829726212763809307548916253159309325122980106195)])
  | 62 => some (mkRow (mkCfg 61 62 79 42 72099123133 288941862192370806713246373297651671442243809382469446164547599837604766555291149621735602776092139076141608072 34 6 6 9006398654111997205876789081182394360754864527032671222687015956600556799888341939828772429934766000595583206796) 8 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838464 [1, 2, 3, 7, 15, 31, 62] [(2, 2602919159552784247301306440157162099348630555390935077916543372730373748808481876416958208653464422348350381640, 6446170948955699557808945360186746564926831377691761835896316389306205219835622389741467372054789388888499552668), (31, 8326807650269502011895601785136818238509752901515436005508411209726582702117659627973390561649665802377312252210, 8859085431950722902605725555512639341320495814267397571219511878166217641845824037514805467898586344366395337989)])
  | 63 => some (mkRow (mkCfg 2 63 44 22 2097152 6588122883467697005 19 1 1 4611686018427387903) 8 4 [1, 2, 3, 4, 5, 7, 9, 10, 15, 21, 31, 63] [(3, 3077177626767108928, 579723209121705727), (7, 7987068754565467914, 2317163444169072681)])
  | 64 => some (mkRow (mkCfg 43 64 77 41 51140075711 1010310235907447618963116618601678863677127790568237783068038824045452061545562425729751071993250804484832615340182 33 6 6 25632492831130032208905889438268397261434776760596074497876016489737755318825671100402347781007448801381682348853601) 9 463168356949264781694283940034751631413079938662562256157830336031652518559744 [1, 2, 4, 8, 16, 32, 64] [(2, 25908296647153953746474813215639614945949142067503422226060798545395937216158002412288088147130170554189933570982440, 2048984554517809420755115008107323906175781798000729015562750671856482784153981817180554231394015372454139756894686)])
  | 65 => some (mkRow (mkCfg 983 65 107 58 293215031690450 8933302897086362413648754614287962970078913492809419489051592910963537843490974714249885477877181155720309209725992825279962848391223449708250806630157527955577554909390036097605169843647142046 46 10 10 4480124903644493500118064760701647587134702897995986193402372360435896306502483359355785135802795638843436178047420341097348783738440108659614945818182419294590190122629062182488080897013749285534) 9 2274603695704144429207922793851734695328874664532780732604028235360429368712447636522519229637284066158253552591876370711361316891746526960427835657786996785688122432099416174952026911960362237406 [1, 2, 3, 4, 5, 6, 8, 13, 16, 32, 65] [(5, 725862980049932483633646329063594231788010825044605815326407499531359232639360818091575147674475941413907749463013520330288446386212377680127159715713835612484063786086341334536833876231119449367, 1726703884618054684362045565818402677352830906177874510481560346763917954817108011291766164075968630708414590761008050517925210999034993043028021893351570368346944315409650662061634108126163011416), (13, 2490277252086246802506781320585784057722008157270091192481541591059630410029541083612119416535367524060504573336425872544531740068843148910441002567772227170126353637379990757349741497799546335277, 1153298348176302160298756800270312695219644887956408950664141914553655151106712551308290682381607074176793270250159960530851674392635704530292365711910405809505279633662185341278628491275559704616)])
  | 66 => some (mkRow (mkCfg 1783 66 114 62 2586475613251480 322257042724601400669211385092789435157718738378399527885486148380768155022695366517093171642866989591502982142850747610439830494927707008933560957521323860163057734612019496397432503983721127516083421548777927301895 49 11 11 307130403040975612879952999102746161191716717976820542847113516277516178561765671553552736555367686363116668998755044734151994072599959050542971522832358896459209786958552532313195176613377716158783916871424632505103802) 9 146355127706272701343310843332455202181385992972896829619940327861124172037682449517884955869914393702069137151741763159046573687077884050633929819057992073587813891779549379505364245902844205184466760531995848856579185 [1, 2, 3, 4, 5, 6, 8, 11, 16, 22, 33, 66] [(2, 51681224633233457382970180888524741758973957675224755314000599529436095653641578963466487980603450239430516032075175872042053981459606853444595204745582808385847324115969681998891905238636988977278687807859034199499274, 184669923652173009829901626407991397712260644249389911789128660765325877710012501110098057931371968588477080460356856525104886340861860525833881821840163266922960486905056435316433582932682815197218084626763745156517053), (3, 33179708540259517196482608870707578553408577489833099902810065144391809893263553244018346871861209564756249911658509702179037501963410433667310142302072306639355825609719627844353356256455133065126017658274065328345249, 260391132353176111699108498396334783802912579968083011154344348521035025495777006573695060056132506802380310495047490349774192788304084276338152056377500842999650330229450367768975459535445569963662274777730831491404046), (11, 41501853650682511174853054866804817804896903680268235022389414926371948055480473812128601340538884221298568750200412452225725465676941563840118737585736706537374004244205683904334698958310997214759261364014063423683712, 80014669818034481846329985785809982927439164834021137332751047886624446714912468771335708327097314553846640414425227578004669994124737948262293636778766061751599773155793545076274034746874031484995636517652524101053816)])
  | 67 => some (mkRow (mkCfg 157 67 91 49 3585668493130 1410737497879996834081633943092386022968504269825657998649430888696326480296604768756311985726891984914174077409012160305149430133392907074596275004502989158451 39 8 8 136728220869749372088426785672016722852709579809171881075623300600385628300945733312762057572438442226752191472789828396610164120948408850495861937843545061825164) 9 80961782630225201176900161650038741819582288465320809362403966328477267454564230397830880594002291298371043836245695137092455515074865885267633376982118978186263 [1, 2, 4, 8, 16, 33, 67] [(67, 127658481698621420213250834429086298087090566425540631812046142961913851914651058532723564317721678116459683121301816287024093981242499109191207910404523889201279, 80961782630225201176900161650038741819582288465320809362403966328477267454564230397830880594002291298371043836245695137092455515074865885267633376982118978186263)])
  | 68 => some (mkRow (mkCfg 23 68 70 37 5975606673 116039807414735164565268681907835545502023836515767616977785150729847946564137406548759134994796598985 30 5 5 1514842828128790118058259197953455567825714125432833819718852813419407399366017240878332194682232411592) 9 41538374868278621028243970633760768 [1, 2, 4, 8, 17, 34, 68] [(2, 1438502459229065594748810889982609286983642498504175900144961430166477849200606898660483376433062351148, 1506205299561183852323239238883480800961572149138848947726995652682029100736148457655359157635125691936), (17, 210493133619277361100808990258041682874259684584903954991693718168368047722689034694456940191252193865, 1427459316577751848272990938325958865774922785504384178313970358856937381285633381196437352926054781430)])
  | 69 => some (mkRow (mkCfg 103 69 86 46 683191691046 349084104266387826059865664016045568526633655295476528874501369197041270857425621497633841913408890331725222750879424965426144212382599877527977 37 7 7 19859642886595977005008885901658476947597252584182995848624228702817071914896864400436495278047187815788912032748059166943590752819591790850237889) 9 15221007163598625427799422083246925791875144806448130937491694112881125196110846021428473950579049354784423064700220148965955627431580954727762228 [1, 2, 3, 4, 5, 8, 11, 17, 23, 34, 69] [(3, 17862161359780024334628620228334311903982840197849119309253776953656111240275117075607094375416487781097470350170280049718337797463058823492596114, 15090098765681535874252814168788211085544525271049893483416663052895565479819698028594405680719360556417966623108125635059812908060635462001043005), (23, 5197853156616985684013813768449638822659967358645458370972419557007778694444464851130883077614226637701769615560773789860745959763291012954778299, 17567487328788422530182903081925795472868009838863277429622096066573568347442967165203074709568161819936271201698479837692167942899931746619346472)])
  | 70 => some (mkRow (mkCfg 83 70 84 45 423908097456 40780341473151812467598646339368423469373528222564014617477747892354855252874887918935153934145886770658046788368280078019097886107292108042774839 36 7 7 2038621609874273081060860928749576026129209827140086159451171597193726476741643397684702332700025982768620977550845448636081892170301513051088855618) 9 1110757668622738145185625510389539235229270500746910822074711183855299393889823477699789765310170161704307074571612358102250166524797655664885242144 [1, 2, 3, 4, 5, 7, 8, 10, 14, 17, 35, 70] [(2, 1485001855630219047649039344853442713310274067651159020998304422543455506187245836782118427061262541106713832269094517075144886231859222657756807343, 1114930977840912950452498062044665851391936827622518708401641352156872019565872819094497834487936783898297361475423644692232405107450230006690306968), (5, 2010721006117419756432730557550809341263506792036210401835138744203341588068111291449975287179982111680922578538624675569927076920862162427177951306, 1162713048449811345727129455080624780434024256806668424849762665174114325056156725675642480536138047908513705228566039619882430350472758044765445327), (7, 605819368271847453175505047435847483975767587522600235970641971152043653364277427388496559032734065941747114004302592045444543221834070834679646134, 1428905762464208075909719379127890809419983104161307731033601651028159389736618080147530244936248976839577195941473388910866325469002096550374737977)])
  | 71 => some (mkRow (mkCfg 293 71 96 52 15370647192391 6987865083921396342497519814569472181657786491009582686161754371027231907002196771447078597012587473677498966307319429599131918250006813698171521641600956899814040374891706085844108251508941 41 9 9 1299081481246885054402309001809603276297823542003505661793703219574657230164132979511330014399675801336655974842902845336057970504855628813099455065301633200980333063858252846101508105460112105) 9 148355991546999867384197932809081381069189690813206680257965819431158060414239468081837675840181183203644217136132773521288829771840475557098472181106935414657010773498412117928056431110332660 [1, 2, 4, 8, 17, 35, 71] [(71, 1212440754702360398478597350413695376439336487745088062666163641870186832399297263148558525090582102702140049390931169298052724751353619665147330890420928581929570750970251483188995474639110434, 148355991546999867384197932809081381069189690813206680257965819431158060414239468081837675840181183203644217136132773521288829771840475557098472181106935414657010773498412117928056431110332660)])
  | 72 => some (mkRow (mkCfg 103 72 86 46 683191691046 732082427430463762197099397022577996126766823470219193482218295414313495261191856975005806836389281176958214342452287825093369187286594098357553089812 37 7 7 41648689798910526368008395086434878247607473451424538109933998472570228000469788971104196945347216022257348447301657778074085234457112563365158090431925) 9 23190032341967191474819244498839391310829908025692575560743646987792358746855649634728992319665820447419935373188589633761016494021629809787219338351842 [1, 2, 3, 4, 6, 9, 12, 18, 24, 36, 72] [(2, 17367650445482173271716644242508870502716966855836315918085252760048357065002410248020520612591723600741843084109945665147208939732131876877962148539529, 27597246887743271876725854142709201831139573375903353727596294064674339597340076584146537492583212846876951175311583642661227065315078384532322104053189), (3, 33164700578363017005283071549164728319319286363152489425481824678288313901893908931751850000553448527222037124326676730605466921550730491109916107761506, 22307672040229509402522410517339184989177490124509211913856507631389719492043338209769520903902060101537943900086318032374029192984122547573430888425888)])
  | 73 => some (mkRow (mkCfg 547 73 103 56 131732347418516 8451236971907603705846956775191519977476131331194018472099921137585330205006252655288778326742786321996828115838448211306296322423057940700467099159065671249738771938993356448996179315784936753361534769328396908693510 44 10 10 3008963527425605878841330064302367410804178660115238636949876681972043324796221973244876189972101458626948218593670493965304865362669343637587319838402139606232149803623102745257942288895121810503939576210097867346604212) 9 1633965395304700605071215761624305817899527469484598525223386843180775241340285311027529951834395703879522592859060943116911161656488427075238516740044387719631908641570516727034635220787029003482529623292571008689700111 [1, 2, 4, 9, 18, 36, 73] [(73, 118653928319706891551309914916611622535337335914103565951089245955559029311898938058452782076845186177917694514713670192923524457434713185166854239459457296045081735029528528617128497696856617047486623663452436721522059, 1633965395304700605071215761624305817899527469484598525223386843180775241340285311027529951834395703879522592859060943116911161656488427075238516740044387719631908641570516727034635220787029003482529623292571008689700111)])
  | 74 => some (mkRow (mkCfg 19 74 70 37 7233629131 115193441176851485913478404389805250618720332443434993390953700379139469889627360124791145211856895217805408590 30 5 5 1316239442670853505550046854493777827608785077381936409959877676606959108573063149103366218018365527543559489959) 9 39614081257132168796771975168 [1, 2, 4, 9, 18, 37, 74] [(2, 914496822474695450798563678931473573042720493255558256452212954374388410562602596503191771671307798109347694987, 112763400922984471981658206302672787228575067131043943018866055613837852376872344896737972345996348970848239881), (37, 249022133988310515079507243226607650393712307399806358045383828072105734730016181705095729975034773737442713774, 555024403907982884343288852842588460864768215305522380157787132859786691008281148420412304598640382679508693409)])
  | 75 => some (mkRow (mkCfg 3 75 51 26 22369622 482390458495319084078341432918760053646198336 22 2 2 392492094318945890229648227215971432415009130) 9 64 [1, 2, 3, 4, 6, 7, 9, 12, 15, 18, 25, 37, 75] [(3, 223813412293228917844953928039680069662187866, 921420699327564158088334645649837124193118486), (5, 185930370461856619557279960411026344848222341, 365966316765541513238992122690576082553619877)])
  | 76 => some (mkRow (mkCfg 23 76 72 38 11951213346 127587117537389015119105803839278221843843143589804160833393044710176630155705786259757238831078533840564384698819 31 5 5 1665587303780685422875699783142728139264141311124291353675579583558129846266228526936215319343127889935808399985032) 9 41538374868278621028243970633760768 [1, 2, 4, 9, 19, 38, 76] [(2, 1014918209815955704894326308006151240141925579772051987673356990456954893190121315827331121940655565854994265784626, 1412097267012116307750973757014405282238884600009243625393909009908402940547792743683192323789544891377754965153929), (19, 619198936750186167080724813669237155698864683342333894738032393182820670348231067372034606922890683744652723488961, 1708734384304688384908093418334686734301139936497250215865026285839481221391306851540933329640466337602212193321454)])
  | 77 => some (mkRow (mkCfg 137 77 89 48 2054561873801 1622485408157067976482722335671583467270613080202197846873249744653513207309650599310963563962583733446656207049234125568413504738620121886481636676778644500142494331000627464847762975 38 8 8 143965441003162020860008297622774712156391360747172572474970330832026916942099557500264173378048925252133845782260778907323101337144508779656673745796630783215541241366412981388150053910) 9 103349163967325962501506885070367000942247145083639067942687849865430871997494927256093380542365036865926035978342425470059402401503482547112623644261328708691234683714914883280792529181 [1, 2, 3, 4, 5, 7, 9, 11, 19, 38, 77] [(7, 115270372315478558881113688302904314336034304207378575028223021619918018587221949845594802872880941534697313618228235871117562509489200046353546531424454441107184466347879927216433232231, 135428280797179464195936338621738637840972365789754853199848798403123866854367099638635580936211752198460449380454238916533028734373393592772620190701776529520178126863148321150893042250), (11, 140233951491589105817537851329384567956194020158449928182544241134533887955923022094815517541210410134286071258004893097759319583699622733591215705393607170602555225486593008813323214900, 110785761325329803217390450788165148876770781032483234700884132197760958728325053686302151044242804605678496193767212834184947174660441146023609413549060916938630843230630755772697154142)])
  | 78 => some (mkRow (mkCfg 3 78 51 26 22369622 30872989343700421381013851706800643433356693520 22 2 2 25119494036412536974697486541822171674560584342) 9 64 [1, 2, 3, 4, 6, 9, 13, 19, 26, 39, 78] [(2, 32320058874397719205597538989491088315554893829, 38031953647475811128867289026231029585968432648), (3, 55091292351928711759368465874990090205280626000, 5720231064893047184178412782727097050852369764), (13, 46571651941796716892687834244106005346674939010, 25002274842671154416755946844300385516558565537)])
  | 79 => some (mkRow (mkCfg 211 79 93 50 5336018515842 126455267049660874555943334650796286037117242183002538918597508435987693574692082980008368944423974364089968951591838009817162881727455799404695983371461076820146552606143023513285651572610 40 8 8 14606803420137797984918616213683577108830083297834689376123764766918536530761586500999195058572632803396982156462765313819882346145465098277879894911311697984741058152092350201923115224733973) 9 2277077611481574851304085910324724675399371104855249151719049688798528475737002547180389262349636281174082568420399889027242565822008166570173227087377895133317340088659303349446918194538884 [1, 2, 4, 9, 19, 39, 79] [(79, 10417045242320888952347645885809838987171739830719058706708025971645117538063225931056321921260813616061529534606552973017207616866115607072018300974559555896269455052661908427727360724537605, 2277077611481574851304085910324724675399371104855249151719049688798528475737002547180389262349636281174082568420399889027242565822008166570173227087377895133317340088659303349446918194538884)])
  | 80 => some (mkRow (mkCfg 1567 80 114 62 2943003202570127 6943914181449272304533214282632600129590668853825003081292152754737920038867300138863697514705186534185833416995476958584519666047952642464657725026174481913506694339557833035254203440766326668993974374592727660196038514844861110187963066961613998392231088548938 49 11 11 6163005394790481643628569685764247518083529225801359108308998317313459060554712514365460933192029725120074422269333671292714285412002748930257923044537929526981102483211336836012812002543558575780104909631684950635978276193878588751518480794115568129669163871663238) 9 3924381815267240585048478928594921342560255134854466959623168675823320218101864012963468654649199913222946099505717789351267129771899404330392547526046448664215764880651140528378089475932864303424568493003702039369222645763508960186394537174411780754480989182641349 [1, 2, 4, 5, 8, 10, 16, 20, 40, 80] [(2, 2513526437781185985621139172762874217571565483638300618872506456817498748422888653083153572643690841987313021980647100266285686193053385396988052033845120451449413441057309096420842322191192718906629034405471586509124983873395861024105421072642100871909852966910773, 547470535502398342216218240114428188544897877065238930639520781403766144149650692593909102986226824112504259700068259237576417389705615641546825257354764775184947830738450291091317200808879205208572998053848061857322449531678956759871810863055998480306688661878930), (5, 3633790643101182124538025038386236415418278211055067081268677164717003343310168850903678125257138469059507377392652800676008847970975264133856636774283962487616458224078794323080368153954034490025651187609246684626257980773343105507991504134152324285302920792787177, 3386646694240967132601789471551293323426742659075174717089814993843758747874776930899496171848803461802255292355836936009851083326040940706138412145149318668231033154422645385984738411628070466744116161643093683899580933766511127138486042858984225678313481199606253)])
  | 81 => some (mkRow (mkCfg 773 81 107 58 372872414167804 11688571609380237096013588814506612997064651064997931822975904317822753627896075642277385307517671286046371510592660302098969183607459826486000097570633011791721156574713245552015554363452961872614147397409761330166042304981254074897874021597 46 10 10 5146058050601891318744913879135953672502886713963468466944823651231211635940116084675004021972411219215816947436930951637623811151725355408675092924246246847625892571517790108920127322487248079977713430797933029072840348550636165529524892971362) 10 5052541667080316986259223272331740758820976200223707198555260731347785178984765382454959060218308495704834697148052992388380128035182437262428024170217779023908004700182803309773958887393621759515408599805551997961274137042951521494270123390287 [1, 2, 3, 5, 6, 10, 13, 20, 27, 40, 81] [(3, 3085168790455392951326609567780891919296111076955323422528380048449303618843907182835424477900361636319011458364504305147451487611955740589449402995625230083192312316161638513640728037474826069350852826759996673037642425805452254434513548508910, 3320860462534007785275204786171093691971806909319108782238899901496901399491746055059488362236797160187908190170691730703951943000020147509581146642939844137000849860551517166819781095730566031567628140032034604193318411141459093061572613463432)])
  | 82 => some (mkRow (mkCfg 67 82 82 44 262569940962 728419439301227572778826228900936994039128906737571369821744423015188177939646181714650621440748781159302212924948362427850584698684072389457204790120140990731216027765012 35 7 7 31642742904956896492472625000191687921095793498545675612143376646001939239239044785124587123452018309780154023668019071300682113745369525007200685208257477080894787015350576) 10 1524291284333980581729295522359944485228807686848130444755447734192076044345588681699368214386470689042884243711624327585667956874652483059712 [1, 2, 5, 10, 20, 41, 82] [(2, 15628493798638007668849674296198231025004393358880683652840518360021388310980696302447200411564290280343581384612565157648334049714768646428511575678154895425047944497994798, 12628333408884635032999599929905090702175354275354329442227783303100636930463083904828341405258105051269940756963106350461629346472360969830283062442502115840500122614764689), (41, 26211443323698280539023923323306803710421168755183789505253478674429963519059960317531577955125314192298607629442325776906218641662273917801953893420338669042958828963190182, 20787377807559377090275767710571770829148598514084365833649221217291176294604651301408020912541767351569575142947289993948798210504995114460875363745507113499785059831416501)])
  | 83 => some (mkRow (mkCfg 457 83 102 55 78837630238434 2730831926161645010403713398674423904849983570079984725233392218447067645150985133384208319052160484809397401289866164799470369281195546957001861064255922010127770154734721855612406487600982340032508861938348010149542729480 44 9 9 659166892089886411727539853544686649875981420288571583812766743666383037916733582037577446396267750433222647787789403490074092858436120942784592440795789710555772373285972382884661851644244710030055646156714246502481200171034) 10 582276680337629263125513001918135936023138507957392504721375742659712752267188148572275935525179111880099139272967369337815469970421438616903360152455564837738629026287869059115281062678621541590852851186408208174844590807607 [1, 2, 5, 10, 20, 41, 83] [(83, 340667709985144194530173860657116028538841511919657815555532181441921420703816670958243653043829225055291822785642053021394368102417983455152933704759705404215541372210764094771958630404980749640703506611458767363973197350426, 582276680337629263125513001918135936023138507957392504721375742659712752267188148572275935525179111880099139272967369337815469970421438616903360152455564837738629026287869059115281062678621541590852851186408208174844590807607)])
  | 84 => some (mkRow (mkCfg 229 84 95 51 9833186959325 144421192589502440619738689418462176073315454259735683164598211938781047157367516930300659701989878416884764852245573706778829815967307360566732169871324788922900126338953333520861399820313509410811753 41 8 8 17443564316324180380466219348859001012028571646069592862331785957697701910544182528271098896510027310111421352630096157206967445555772801451158918701008927080609167266656668736005466803899014298200251161) 10 8660588774602672036104490385694414533723386939278470153854299455209213205747351510462036597377234804461335786260081490006164985034208413414423808016964010853990448425061919339663916926308388050111348597 [1, 2, 3, 5, 6, 7, 10, 12, 14, 21, 28, 42, 84] [(2, 8582459315086174335748785885082673630734617617432320770758440546860684305365777344484597015458942393986380664770390002570904571731007721802063423118232195958461963601202768388475890656058533010049488326, 15706714300244093287921901827262353834568480320282737903517085984468904412747103737025828325728126358123563439110741746383602468300163836460390971609010509607468834447959429380360909149132878086967167892), (3, 9885415912713130811223988630394848340817185801338145764433158327325857252337673710516563405434092072003998059811728091086495111155722342412917880444456850086240376086955010251199612669940534678533146054, 16351511061241678974569584610528167321980751044832846123202980655577619052110971029219939812643254851678933614735604871127308509610225229302979259608808001367526322990532204438074798739723074637220426900), (7, 10104081925845339019113143916042491739508759206347931002465393970681012463693091165015244208375362449887100806383770703742915860949983435599203040218226403361710787143335472263167916003774248345817829321, 4028698933250897006878855820246930559447923825065598524434844699841055127449594306335798562008176488382101430664797103700009773226981209666267726047105912620933692706667087659462641775785333296344011406)])
  | 85 => some (mkRow (mkCfg 2 85 46 23 4194304 27632590162620095421855451 20 1 1 19342813113834066795298815) 10 4 [1, 2, 4, 5, 8, 10, 17, 21, 42, 85] [(5, 7801209518173909656078588, 35915647329830652015897977), (17, 21392119139268643399321556, 4294967296)])
  | 86 => some (mkRow (mkCfg 457 86 102 55 78837630238434 366526056679279754038922775133239388217852975613464328095530173292845107594475441564605391661880093762495832250230106063458488568243059436286103483816091862744542299874702810172241247378264020247286785589230745995592565389808546161 44 9 9 88471882629125725960142954172220588618285708001345182344711129728860321326921834562385255479348845142818159504221319878913015295120321786073765990809585406916573385227611107501525399775963589256252880540726118110794973049669401191438) 10 20580624992937816840835901504595455622893318855220600176295798954425119224305349636208980557002389331310768094102496083273690879764749050726369304283828814498104699771251747171327211651250649720998034289261918714040856856302739454846 [1, 2, 5, 10, 21, 43, 86] [(2, 31802306557681293172914483078819101398436131122235384276109555229141682614768578287665882249594809713758297805421679948092687033690399925617159550809153339285612488709389453539892073767106499274258347093176628865077035795255510709944, 51134483934314602010749528031815608030437398998054014842765694318534708749375988949613622818170188004261189396105570425821711921201010499506093467026373929266300601868801580022298976761248499883412684623309163790038008480432269840587), (43, 45272984840315281638517431827411316541984038622314729210914021320129407631927705678515138208784369169216292336297443742767639270957148054271310337805649326891939664498725912334104587983658125401909131967811508507170128998394363578273, 17728045710815586369261322218868101611490077822701675553688972476589874353458073853746149233934796031055764580955314756144932733015593189538488387148070798325849189937699349864852807346028813227593058168847056674714043028375355694149)])
  | 87 => some (mkRow (mkCfg 691 87 107 58 417120660132724 12860388599531462147560227056632516670223585705695698242627966517943563501612283918639072156253011874310254817620772165027688196712517393672625300327613979795612110448233995961193759219165393587199282169218033287006129487647958251766735338186818808475442892101 46 10 10 5301993599257532871616834891847386084439309598604254083067299841877760553093971600557723784426681888716107704758781176746667753918689789855785931188274945928976690522557173755577687484978803681699677648353801000816839046682603177582302618474215446856201104777458) 10 2272571012990206227847279779198325854315639187494849022741229802375607684889390274329643564564370331990148122659247624270293534652563210561925714817068259795037023827694646478601275308656720380032714527327099191352248760640562498573554698944238407513298914354735 [1, 2, 3, 5, 7, 10, 14, 21, 29, 43, 87] [(3, 2830064535723269620183068752989666745035374386359694964322027148523758595296574336725122891075904688166629213870384303542911407390781032170041324735500601572217010074474510819417460240084299797527413243868453352392011382249691653780950723998152318664302896806534, 2076823064632927644643252220250432525422178867179537714099316584374431750987323246787294096706395799742727319263740509191802117312102150157271623256083137409281965427354679130938535516075645443098739035401553962687714538491195333854821749891433198107578280114566), (29, 3686847181063380967709893270942477453737485592086546036170982883770880948261712077574474557747724015607907200097344828485430032728265585912449210627466166528291512993054925532205223502568668872052777048576811952494991855989523149319677392560163675690512272370782, 1599336230710189036462780254817730764600417293321484932304944308307867308024148512213669649521106152669834539270301779282029693182999774227398145595528479444543448377651742901735575865505765129822366413588929391398237943421469749331636275750535254590245572059696)])
  | 88 => some (mkRow (mkCfg 2087 88 119 65 17677761450608100 284455473382160927177038466671721612515990307584990021338901991121173278035103108812525771147761009556028414827201089437673197100114340505831977688729539418693264677516878317110273244854627019849981187459830083649283705216824139751493001690390525056206697561265027839563035987635059886645141012587897293002077148823 51 12 12 393122158313230384605002476413619546963282849788631307720114337313958053880073741596308565932353071353956873048631991938844020019633065186211643909678622271542324324721477625277557968584397296762874894663687776770173216494883298623408700683721926281576584999682086786768916321243913261388670591330277797926344820418142) 10 334973395660305022356564956323721770388852339860775267793313763692097416467449471917199629854617104628764036925824870324713820801295324516927836895745296092924550911989608043429589760890074448192776222353070771706397129864829484610062930847522706007980861701289232412153871668407698757753557481301978076404995020792602 [1, 2, 4, 5, 8, 11, 22, 44, 88] [(2, 318219693394755435105959563691943573861965763255172540024912687717136994330697497570801014575810809095790028994048735794321185506036404440337311108878898476260078697885434629379998216085246558555346451008365886639805246343357243151988844972578246469393456468105793131205593688710555486588985462746338803604592214193230, 142351857149801200485846640891181688957431570927285324453566480583989052568987174065809366438659090810139769203527780742364604228400133116059406168979836706769093354311628162135945765446067284049656360580164753583298691301080552192028486103703380526620923148306580799711730344627082359676882350385296436423665102180395), (11, 28338237938137948291505642915098829688247007340611999537627916483684062173345479504468749313777055922091985123783983283422605807407742692351208286724578538177968227690537766901261320985033582470453223222600882417215488292315336470911313976709249747055753074319313553411148785504848830487420645048057572209738540759035, 269833973820230724814361021255408314710986856653175382551013508946821477845636475311291803104759932616655793106072689102470532156687294376446874938086510729540923759394068255780592379331103257044330407948079894372788875632814642850498412078506444717918562209840016410038919544958251586534704935279101698976254388905597)])
  | 89 => some (mkRow (mkCfg 1361 89 114 62 3388454091423504 4150286594400981974290589360044373760471721909294902031366673103797890384401707639578738519269767033179524890344409396973602805706616591212093722980289056892644630646755370220622963749417951078406932912562852301282381627369482058947275305893051576623200592140481823352403810823465360967010383 49 11 11 3392088799826949397534234291834317275155428274257311400277939104938579005758223586921890726848135891958380538015773711004327754574119569789529257590518045460115173398343543266503622816494652125432847565275879241577740045632058931706949677998886072761726498137461738367789505415387542716266857348) 10 2289188294657326654436938131662124733717212996791292055651025310772698750066842624732886066049209356277690364067567332028284463424452465083560094129133573583223879457184829441636105912098858054644346351926355141487371622656807844062976523096896975643249976986333712348795793329624933467731403137 [1, 2, 5, 11, 22, 44, 89] [(89, 2286615317759977965178961706086962090235934230427728893633931172064762728906789148069735634166699769252750757744422096637286079305474535675883321159077957502958614239971153050284369295348779127721802636873673615227385499968868014916777103354298106625876015180826369086132860939935485076022954241, 2289188294657326654436938131662124733717212996791292055651025310772698750066842624732886066049209356277690364067567332028284463424452465083560094129133573583223879457184829441636105912098858054644346351926355141487371622656807844062976523096896975643249976986333712348795793329624933467731403137)])
  | 90 => some (mkRow (mkCfg 337 90 100 54 53455188455437 22061835136312717808500551377292369580667785557315329924232973535715318594846891808591847159814785253771877639631205749088181862055132705105412101749752571803287112543868461833827325783108817916706452951052189812301801320310050991261936556123 43 9 9 4476286267769536269319283792993111107712851794522275704765770341769573712441921697982948299018739685475757881713173156865858669334648415789977001251667426473738943829258225318383680636614182561901856782764590839479648724560429991702752655682259) 10 3313210132631948351965281079164966179327938832968563469241297090724364851907829394766119461377092685022506255710636090828886494589470071075299948484200247399936042076090190150503006871178156501282167380664419869769980125429858810903384956464409 [1, 2, 3, 4, 5, 7, 9, 11, 15, 18, 22, 30, 45, 90] [(2, 428348418040453420031329546928844696057924588073000326815710970328048000520884625099157332714078245370030220770743828806887773164786613516998507101420027152184616039124280087245861564529840762262462977898240860432551267357015487656491612506448, 3327555746256841566201458215451205545799486208212814522308026662818678788141942763846082561559795626049173874216770965476171381293456453919823254545768005840161225562470514345700710676484846497888683207645899529976949959907523637931471419043864), (3, 2964453666947735728076265449354980627148888838844586987091405014065111117826755395559771723439145329275199974803630464961521865706735195447801662970057828229082120395157083847815400017782578828652607957383573086020845340091671021315754845365809, 549359250334411317451914172385173083540121270717069042633015466328044658155966783513814054702002864942373332729848713545835077122655352322404129971176590246925107962777640877545383966438546410809549581095248827111585106569710485947185548814857), (5, 312022146013288214882643977740634471795420572000184201664399626918519721664840743331252114580471057290789802616525166083738884021990458710705106907698867764357711949617425835390266727171459158827030064345386205148426141157228187740789973348662, 3635738760143244267691935365236264577777459991721383158290753300929546321439780416389863852782582181893323727000779813336933371952573985607664984623033937423207918266959121344064410207459070624812602339843716222362962105161517970085420061575797)])
  | 91 => some (mkRow (mkCfg 1787 91 116 63 5161372152688739 19584147790946695168028052375969859282435010648455560078277296515756624993276989740777089499048866347900626682157668978199162997843061019919576287722912880171863661052780935673752450185166618666787935141490971201057527457546773540092292873076463767910819842662649135997831113827365556990973171615797 50 11 11 18687272497496240569139025225512585577068642399568372302564117967658626522126927211132973771442780799478744317408254392287112956833264869625133310963988165818699850078365547966521754214483295506963187954541388292976501811301392547292138497032594544033057781580337637073616220989279451201738451062449448) 10 6408580834020346456570667201038163464725265336660206855699486757938658731883929347310077640467048836136822516010182460556174882428819665535046094650124229364078292298328035816410040886923610779277842438685176088304555486292622196603499821642914768484772081095978749937314018004736923379062409668114564 [1, 2, 3, 5, 6, 7, 11, 13, 22, 45, 91] [(7, 12127987833217815662415578203374847598482979080351770655005350935843543122987398018176947042674260417587857134440895829847448038475226292160278456514976116011097575287581716359652644419298594741307201509122162801307277499745393015990207505191555498697319622534999574612344800284070736143302471932205315, 5381388586685796466702192288955106654392096605928594706008984321433202117357191675114684195329666872015651500156733432731278110514569283224435251851315054178961875235510859811426400767559213613787235899667691824385251784072539987162957637450436078284840148508966138253497286576865307762498372258648890), (13, 11537140535184968194857347852875381662667600914807902337787637000025121678008778773074716177424812842353080511760220353997976923141459057848512155253771134033400850151226777374086967923778958631486423229146254756580605903468333425123367145169699680300593244810999764872602329062251413815472368695443103, 547603109293814688112464875786645111679397874484207946953717568888294450124136676234989540833857279929858791236190259850238587578152644761932308388942655249389369224379419720851213536043184362882164056198437743829312136247300477854833334066088541746127315916794294680872912176349797050328250407746637)])
  | 92 => some (mkRow (mkCfg 521 92 105 57 276612645059225 13042547831089182289270651709261933867242976516499620804179557797120197976055320285044856292535728480955866957663156399752872666372613084714408343307324188874696713213988279344057999419779633780339760722179561469550957880194228215149595562696827106143364721866834713631785250 45 10 10 4496627542023929447774479906802567398759001502650016333378386882268286684665569931776839468775604840906897182495059872014778329755293160610142833812161807213540701106229152481634641811669481388758519860263294723779078405795936753880752920426190234956993157791335246871578859562) 10 3740487492628807033093519702785876383909363215867239439978718809792590211945596035919300132408666713553814186088994047892564472584135649453300518409638447125514499786670334074914626133881351956622305092010171620506537935011537790903269901226672674919750845827870651965430109671 [1, 2, 4, 5, 11, 23, 46, 92] [(2, 2643316587362256355282067319696816798455068601241302074060264175991574881927394841111121508694317578720722269535122733670291902507840996173852830664627227400298553097787796736439101517187442768683653388178554940431422339423615890080521099414000365770464839807621402443388424465, 4245545733538566601314603135430887770520309291190039041973422124608797503198602004516470278076044069993341420134972254601988244266518215573744581369943587599354324816866391830961088262148837586883870728054592365195780035712823297158318099448861539375032167705726018706317770947), (23, 2804982078312283434499832113017858975138345281550908636574895854751309928098288104635845801315950630096096374653593609377781351371431990227703840432874412459811599925227153899335095571191260468929895473110965050333846412964971463742825032614563125964695063099386001266286411800, 2955011105373511751427599206594115079498608217098469709001578458628567880729653193494562881413720157101781021639172070214377211591377365081901465786998741867689667173635973414720707613853623410180818227274017048427693439776123978537982792730646339682545699184310340229003473266)])
  | 93 => some (mkRow (mkCfg 3433 93 123 67 42986878121082556 399371626469861270708932010508068640506604094617214948264319121895388265541334818257108944744290706112585573949556496532578475117865542240893250894252693085075293207643582483671649135292595832521816231423826292501746636674910717792404251143901247680762450119663881633219551428651600507343637542540390390000863362396688384616559710278 53 12 12 745833595702701603128694354832321592888827533903945888758830381124515386868293639284292716267735238989077752020730292377344953622636406573079098611369131222102692973233974834221789426981092265945514655961776833508704799124011226379198818985609319506304796336151732173879478829099990343393769503746199249887960897234965659505505043262338) 10 118879423812139437949805873272366463837500249231445280912439107842741872249014575628327233698146875456325842662527599877623499067250214263767937764069604123329642489459484931156059472448917562099918783448393140368926968642052953157806366808224319350675977938502076029845215968354307889092024930292536899918435659332950795291413085963399 [1, 2, 3, 5, 7, 11, 15, 23, 31, 46, 93] [(3, 44919663816678037722132266460282334550244836281378124824389745701426782092251866463396047406604937085812520591912147977881751331170952685167761108536415142982469985141733585675559135815010549357772681075078970917685443822947732358514018608277442491841850326646361959606432555412983095620081087438128381914516380922241989389123487365167, 127578065526324366557050380602864516953942440939540830596539116185713315875569089837296418386626443314184247630828930769778266293377155442934504369743346521276197035911508778197840351628171040800043999853641208411398174798565755678720953824152354711575697905045532832025179014445923024033271878754287113770600669011401811223935716369376), (31, 380196751822215618427998745407695981530620753391770383931023089409453479466215249910422249932731446933978604470116652993520092386690984294041806875288491505186794614496524373484405497178881093699762371834636653794801760516004202503239415310678728795173420213692657314094692983898906716904894469568802493759054763368785452064020993563946, 380851771864326480171586675843431342635788139930479470547305199227846390291929361809855407087375019015961964464986502836716010983616680453813719404204444212578162191071446394216035377661578440259774127105880752299186764065596648191152032431028629249184760935549875686507237256583998020164055704857971596967483353757807741801967948059342)])
  | 94 => some (mkRow (mkCfg 419 94 102 55 85987582384163 1662852708887465133011114354531410013559638398267172887446677693958350950504347957680663141013061911464566346999995594621697634420286605908632105883849381866498982328516035643043052728064526423373431117006942333002083673228971014785203459206346488681867 44 9 9 382903595536036907769194720271482195745426857235942617499003203513637699703857428868296076944479304572954000156141025935954308469996110319001216560636809862765621459302877096360946059647236383991927527734632288065208831552565965391434882218105769941712731) 10 179299341726411043142037063982926448022704650565041115796194819967937114788313935780013149220255310233508232082330244751592588648658862565543070368666613228682434863056479194705272577463606958185440704792074313591491904014234858853548460550659840927153399 [1, 2, 5, 11, 23, 47, 94] [(2, 111283135036532701824081051275738265496339614162689664668802548723529661757020639203816950319488122528054318854397172988185811982766282176468983723836373888619282523852686910735009528847090567375701040239254361927266359699160622174838775191274178444366478, 313673039838055642283270168187496286051524948953940723852319275644854189018126753734071806234556817567896125002826738595231249837147926443437022691625306453406012025358534774798018486720284218598833731357255870715901170080316311528978148525769793848837822), (47, 351308080034588595347669891759590729711275506894977944629825940769425867654028636557584085388703091691790690030412853157752257498408517090648965838213533119309055638798298084108673296708787167848988817544618710720216482866754925435828757784691885030709508, 370418070229061412323640689793223315198538747416751072669232553612116723444274118712747579695507126297975905057076016496158259766089236156016679720025823174042253663159862166456547081316850615481504684394714947761137765940868678922931150636541097440573020)])
  | 95 => some (mkRow (mkCfg 383 95 100 54 47034983053478 818388443781260658437931556660357792007666688529184808893841413084975451095200090138081827945783001339823226780295392659486602338944558036840302329577192686375688393226801557510448251737799093043012788904486900850851289683953566374217109814463130657218299 43 9 9 179121671468691572580319333441960403000071178983532506511245139028417822091550434250713547268832617736386627668788078678548530673139808514174906239193895630666789252887486537585157032521631025639106391866197724744123727188828720787722151762115359012510639883) 10 25404130089849851934630721456730650403281723397054388274252753685138915851709170679509754907252111772438808991028819350258677467965942248881497077003804413676418542958172099540988659651247894017875944826728196628252977315670893219743673728087919765200423512 [1, 2, 4, 5, 9, 11, 19, 23, 47, 95] [(5, 120606968642943625661173710792040300995517493258881709997277128147697712559172855912337957864941762275772484211028850766534540978183306414176953782255248261955204309464224595774381619055335932793516646664303351537013251756194057013202054657997638922595535440, 102306876398308927546014911841921444768856151349636443496599200346698218889953960232307915629507947406161763008259367355690968792022509332821457776993746820166218362241790393663478302946610837449231695077422450290548830107684074541537505596613822372128504565), (19, 144848236699475389451661370918429305799875736060759338804362552283682947024798823438873658943477225418785464026130023351901254182808241377385420327227654088959161863994655469881833706033047371953879144985706874935762212823956094655120144522130780984144389905, 32547858947993414363534879822948115604040714410851551200922692775722006702475179444120182574823114521477349597304095241237456438134859835790290096722780644568903715865592765750540234811974540940655729381834499389744129203709927657920552262895092110351006901)])
  | 96 => some (mkRow (mkCfg 2579 96 121 66 28610692630801942 24330792766464251616093663053843313905472304328750378921229979383401951975051532474151096583036186925877785679008312952289822384585374197810644880480616172843296015662950985012549131861568276051935640660280490877693990970212403251336164713213146727509818555101295246397494290260789794125086973964915115368999945012212721752874722922678502384690 52 12 12 38495988524327848669598452370709639771061649696240806942150179737004519363198430255757323193030824847283938943487909404484624419183890677512114632944983573965646548174503426714550649294220596345182968259158002701858944750013479041231663316073641754381076481557098326184161884028878212983459475765938279204565728816585827630338407100728670423222300) 10 37279826376205406097139739744660381182045521966590831616235073661093683433867752033990534663539635144519055661025320238471947376338866976224335105334030791530538212801636830534138315355498139871865253058904453771092731008960074193372276831499133168062618734855810429854149324026817870562179765641292210069043573332068060757230705726412057004251570 [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96] [(2, 35418013984116733532771617645370990385808917648578257194870891490414068834831773453424532831600201475445505948888806127147172999502721062606057664747616107869855435514004365678519572820523237205833305856569560652754960155600137503249281181303839318174274716066795810794755385821967318669723596783723852146595957649495494366489317456430141717701821, 18942730164954124884957895170172674471876919371961574638447826266296548790589413228794711869051655227460499675758286590357000992089679878982148451147155563838132716203308566382475802060760158740733108408750460730148784791335661836695064237312539204904394517377403870391136217808278329083366209797572528010703979327474087008191866277824440679266535), (3, 13922554791870704330672089170955626802775422218517164282322607029256144287959298637156845419341673612615229526089243354339548027237598336547284993688440239481192861954293487529548986273817313738917210923618896581306375662634324653476213113661661084808123078512939222277169415737829737634957660605841983593363427914337694553033643069551575240418850, 13744484616596120372683223396051573732095969580715007292387305569982265528780931574179746625367829234675120249984618150074523690139274456049823311205110369603688049178895660472040212615588650062510309407656562427767987899402171902228428237264715021628725147792881864513514056946199384148167606341184721912963521804649059863800337548370406412591266)])
  | 97 => some (mkRow (mkCfg 43 97 79 42 102280151422 405876488645988242057395627497280633903215136960238685088786580229712443392063697156867066656008767163643171135846210821299419857463789957286070347712534141916034906128259232 34 6 6 10297456974884670662149491100808438435101933571537004084365827738844742310540250235065425345626111516195617160575775070428564276993650777027668476806141512563424299440669004615) 10 463168356949264781694283940034751631413079938662562256157830336031652518559744 [1, 3, 6, 12, 24, 48, 97] [(97, 3595240188696224642909045989196132060838787562714357612485938544335815157513564824223869962323327115934175677159635858257509928830878711913506939811000822285545450020706740164, 463168356949264781694283940034751631413079938662562256157830336031652518559744)])
  | 98 => some (mkRow (mkCfg 97 98 88 47 1450901941808 4370071846341448723865399607487394763281256223331432272336571886984147756886714226809419402419929803994795238458174101524611240457171502211050412632735960427496697358912638188322055973781798482932963482254 38 7 7 240137857095928866505641964957185638838690774838528010096229422881816384679097394854187678187347265943687618919271659482194187108882215064672335929661074006363923221981608686318325507416871882146964558832829) 10 2508228255056559327717299405517639477515382672702395372151508761915556027554073725754578846110147691358081325939263447624692646145908262187541873345685902047135936580242368983360130194608842238078734041088 [1, 3, 6, 7, 12, 14, 24, 49, 98] [(2, 134117581748049799528242455311068068754922501720485242506095955042852402004769140445722090971405401222797963295827283792133076895303872029498385197498287739649040412826628936173472653602089225543940001957811, 174527210503742549969424534973710134618488313169305657505201808655118950522111844019957868340622668841266732717108394901084098785710409326250029436417499958170767923965711410371644067156246968764710431678253), (7, 239225380855906408732686327692134689150978601794376971508716896530100280231735264071222698175745922784823847045021872313819106671719758059532019567955861342807935784867214123601917580071266262959214038469079, 77100219259946345614119186159086249115302952393376903544375464462060840275859817888852169844594306792088820583607579132678952291645086319094018685938059018242450140114767849041565122703784225610492957300822)])
  | 99 => some (mkRow (mkCfg 2111 99 119 65 17476782637337330 1554736393097852131250897151718844478324139970300452607108298164621992911145246283249499248299085243221950880905569584564460022953231753295505086366748285681018430549857085309168855471248415982173596405925079099969150984777877070618059981093168592835730832645971516896627675208334701984276077774166600708946495733822183924530989534627677479005196630898615 51 12 12 2164997863708964578460073011541973656931739394916109134980881886297690714383582713756723729985269967106677349281543237930905619899306654789769086476082198935265981905932518540616731536540876623167993063160156645935826654251495860635513280133553055067477026984257021739167382079690953614517387870785502701795853449989503717709647862171699454300298388365862452) 10 1770460356496007468409901032985961606532401096819862555621255721901232118024186098531689804580667573304377323172970128975243215138587458326581400090360067039640125255950855657237806934873521636329977853435681472720990828969629069757344419891704081413848535373319122038993268608080486231017697000599451377359315722212116786035658715120424142146503661998190729 [1, 2, 3, 4, 6, 8, 9, 12, 16, 24, 33, 49, 99] [(3, 637811302993833248267157632596329159542804067543010532238403835137346566946445798283557160542343627026553908727217509004127077686203802392044251238107253914137017572072480571549279271359445554802569176207204571176375314260316489627046257600369503861721925427893204418222452003685027072255736283728080117267700259409262756102811406169297220259401195642495241, 1302866053148620830589914648506323184975296541219243649264026861951537059979367032072545063277131958685937314488288683685602056727366056878997856998066655951906319583776453889989567441601776742626155343431797001933591152415600396953037622058242261007343275669018089424978433794359711261444854921907637783924483154573288281196005280692216559893300598309386135), (11, 863392595901479851728065575860639919360331992166392974745012352966638962833952535419818524318204861639670877834515704577844621477265070816521087595702189130717400985976544328781093743591894581322752015072938139903634660278222662727138718042394164714006488636594071688795701255283379140297443334479465197595860868108253115834058009565057486507482842048155781, 86628609726787009862685018151783627766292637332434519522323460520367189399898996576415094392348765902561165871832534817978226503740890829801971034157444304986214380609016595535060893536469145137253356232422335665536748261758818073694639833114745707324987639920755751528608773418656301687409227881508960072409044621798606550830220280464370664960574033389212)])
  | 100 => some (mkRow (mkCfg 263 100 98 53 34247905911563 24925124048298752315011231300659053466210569155523796732253363163568970994737309486640078630097992222417557179634090695195375562007960280410850097084742473081495415357274322068081300621914262698608524270094108181510459638763454015900494699250940735839129052912530776115 42 9 9 4317302129555604393373005029153614811503490613616273176007969400706370465130221661700536431341385268240353499846716567929967289067469524687302673786067481414494511051240955504631866053368889393024537152363123755286229464970295376778760143246383872018291071147836651603704) 11 1179060887908985425455847149945535720636148073902394045350272649927149758449736145906922148243759699487575187292373540803614303436288723669586319984545334989085432182198007809595758228143201409011740955528299021717711916343767597023854662400383925479614065012708659749514 [1, 2, 3, 5, 6, 10, 12, 20, 25, 50, 100] [(2, 1539196188501622395438047051329976862566536452324386070798390602585014496225916293976637571168174086822613838233033746255096315525413039765057638472771318828074044843445152994734963098513893321014538524100523711309794360422495886927752918514189094579519200605866663435842, 480994646724565296910511750173821088819086574725140992018059936296816738342709671238573721087235580802470263941433188736430057320012396143684252679016127320421636978235226655348161182969207388405384934186872608269621291281512565573101385414106351899957854618483076700920), (5, 2134787132856831026389795840637992574562017352214054704189782786482613167313139533606726381035318853291413100489072166969513900219603349272164100972674135749702486603493132438242906159374146295799403378200276029215289366925272356481604997381288132065005017316762428913208, 3999097064602427070394873256871305681903783372561711065921205456336675635381684413491273767003824590427244713426435429828267305276232096379538818183282408723803849125475548067825907615524346209257717276426920447756631163587447700524717978727570715335186704771293602951698)])
  | _ => none

private def okRow (n : ℕ) : Bool := match rows n with
  | none => false
  | some r => rowOK r n

private def okBlock (start cnt : ℕ) : Bool :=
  (List.range cnt).all fun i => okRow (start+i)

private theorem atBlock {start cnt n : ℕ} (ok : okBlock start cnt = true)
    (lo : start ≤ n) (hi : n < start+cnt) : okRow n = true := by
  have h := List.all_eq_true.mp ok (n-start) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block2 : okBlock 2 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block7 : okBlock 7 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block12 : okBlock 12 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block17 : okBlock 17 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block22 : okBlock 22 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block27 : okBlock 27 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block32 : okBlock 32 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block37 : okBlock 37 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block42 : okBlock 42 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block47 : okBlock 47 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block52 : okBlock 52 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block57 : okBlock 57 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block62 : okBlock 62 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block67 : okBlock 67 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block72 : okBlock 72 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block77 : okBlock 77 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block82 : okBlock 82 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block87 : okBlock 87 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block92 : okBlock 92 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem block97 : okBlock 97 4 = true := by decide +kernel

private theorem rowsOK {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 100) : okRow n = true := by
  by_cases b2 : n < 7
  · exact atBlock block2 (by omega) b2
  by_cases b7 : n < 12
  · exact atBlock block7 (by omega) b7
  by_cases b12 : n < 17
  · exact atBlock block12 (by omega) b12
  by_cases b17 : n < 22
  · exact atBlock block17 (by omega) b17
  by_cases b22 : n < 27
  · exact atBlock block22 (by omega) b22
  by_cases b27 : n < 32
  · exact atBlock block27 (by omega) b27
  by_cases b32 : n < 37
  · exact atBlock block32 (by omega) b32
  by_cases b37 : n < 42
  · exact atBlock block37 (by omega) b37
  by_cases b42 : n < 47
  · exact atBlock block42 (by omega) b42
  by_cases b47 : n < 52
  · exact atBlock block47 (by omega) b47
  by_cases b52 : n < 57
  · exact atBlock block52 (by omega) b52
  by_cases b57 : n < 62
  · exact atBlock block57 (by omega) b57
  by_cases b62 : n < 67
  · exact atBlock block62 (by omega) b62
  by_cases b67 : n < 72
  · exact atBlock block67 (by omega) b67
  by_cases b72 : n < 77
  · exact atBlock block72 (by omega) b72
  by_cases b77 : n < 82
  · exact atBlock block77 (by omega) b77
  by_cases b82 : n < 87
  · exact atBlock block82 (by omega) b82
  by_cases b87 : n < 92
  · exact atBlock block87 (by omega) b87
  by_cases b92 : n < 97
  · exact atBlock block92 (by omega) b92
  exact atBlock block97 (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a224480_R1.H1 := by
  intro n hn hb
  by_cases h : n = 1
  · subst n
    exact ⟨2, Nat.prime_two, by decide, degreeOne⟩
  · have hh := rowsOK (by omega : 2 ≤ n) hb
    unfold okRow at hh
    split at hh <;> try contradiction
    exact row_sound hh
