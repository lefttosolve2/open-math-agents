import OMAStatements.S_mo_57828

/-!
# MathOverflow 57828: P = NP -> EXP has circuit size O(2^n / n) (Proof)

Source: https://mathoverflow.net/questions/57828
Title: P = NP -> EXP has circuit size O(2^n/n)
-/

namespace OMA.P_mo_57828

open OMA.S_mo_57828

/-! ### Part 1: Canonical binary encoding / decoding of bit vectors and truth tables -/

private theorem encodeBits_lt : ∀ (k : Nat) (v : Fin k -> Bool), encodeBits v < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, v => by
    have ih := encodeBits_lt k (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    dsimp [encodeBits]
    have hb : (v 0).toNat ≤ 1 := by cases v 0 <;> decide
    rw [Nat.pow_succ]
    omega

private theorem decodeBits_encodeBits :
    ∀ (k : Nat) (v : Fin k -> Bool), decodeBits (k := k) (encodeBits v) = v
  | 0, _ => by
    funext i
    exact Fin.elim0 i
  | k + 1, v => by
    funext i
    cases i with
    | mk iv hlt =>
      cases iv with
      | zero =>
        dsimp [encodeBits, decodeBits]
        change decide (((v 0).toNat + 2 * encodeBits (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % 2 = 1) = v 0
        cases v 0 <;> simp [Bool.toNat]
      | succ j =>
        dsimp [encodeBits, decodeBits]
        have hdiv :
            ((v 0).toNat +
              2 * encodeBits (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) / 2 =
            encodeBits (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
          cases v 0 <;> simp [Bool.toNat] <;> omega
        rw [hdiv]
        have ih := decodeBits_encodeBits k (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        exact congrFun ih ⟨j, Nat.lt_of_succ_lt_succ hlt⟩

private theorem encodeBits_decodeBits :
    ∀ (k : Nat) (m : Nat), m < 2 ^ k -> encodeBits (decodeBits (k := k) m) = m
  | 0, m, hm => by
    dsimp [encodeBits]
    have : 2 ^ 0 = 1 := rfl
    omega
  | k + 1, m, hm => by
    dsimp [encodeBits, decodeBits]
    have hdiv_lt : m / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hm
      omega
    have ih := encodeBits_decodeBits k (m / 2) hdiv_lt
    have htail :
        (fun i : Fin k => decodeBits (k := k) (m / 2) ⟨i.val, Nat.lt_of_succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩) =
        decodeBits (k := k) (m / 2) := rfl
    change (decide (m % 2 = 1)).toNat + 2 * encodeBits (fun i : Fin k => decodeBits (k := k) (m / 2) ⟨i.val, Nat.lt_of_succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩) = m
    rw [htail, ih]
    have hmod : (decide (m % 2 = 1)).toNat = m % 2 := by
      have hlt2 : m % 2 < 2 := Nat.mod_lt m (by decide)
      cases h : m % 2 with
      | zero => rfl
      | succ r =>
        cases r with
        | zero => rfl
        | succ _ => omega
    rw [hmod]
    omega

private theorem encodeTruthTable_lt (n : Nat) (f : TruthTable n) :
    encodeTruthTable f < 2 ^ (2 ^ n) :=
  encodeBits_lt (2 ^ n) _

private theorem decodeTruthTable_encodeTruthTable (n : Nat) (f : TruthTable n) :
    decodeTruthTable (encodeTruthTable f) = f := by
  funext x
  dsimp [decodeTruthTable, encodeTruthTable]
  rw [decodeBits_encodeBits]
  dsimp
  rw [decodeBits_encodeBits]

private theorem encodeTruthTable_decodeTruthTable (n : Nat) (m : Nat) (hm : m < 2 ^ (2 ^ n)) :
    encodeTruthTable (decodeTruthTable (n := n) m) = m := by
  dsimp [encodeTruthTable, decodeTruthTable]
  have hfun :
      (fun idx : Fin (2 ^ n) =>
        decodeBits (k := 2 ^ n) m ⟨encodeBits (decodeBits (k := n) idx.val), encodeBits_lt n _⟩) =
      decodeBits (k := 2 ^ n) m := by
    funext idx
    have heq : encodeBits (decodeBits (k := n) idx.val) = idx.val :=
      encodeBits_decodeBits n idx.val idx.isLt
    have hfin : (⟨encodeBits (decodeBits (k := n) idx.val), encodeBits_lt n _⟩ : Fin (2 ^ n)) = idx :=
      Fin.ext heq
    rw [hfin]
  rw [hfun]
  exact encodeBits_decodeBits (2 ^ n) m hm

/-! ### Part 2: Constructive pigeonhole principle and Shannon circuit counting bound -/

private theorem pigeonhole_missing :
    ∀ {A B : Nat} (f : Fin A -> Fin B), A < B -> ∃ y : Fin B, ∀ x : Fin A, f x ≠ y
  | 0, B, _, hlt => ⟨⟨0, hlt⟩, fun x => Fin.elim0 x⟩
  | A + 1, B, f, hlt => by
    cases B with
    | zero => omega
    | succ B' =>
      let last : Fin (B' + 1) := f ⟨A, Nat.lt_succ_self A⟩
      let swap : Fin (B' + 1) -> Fin (B' + 1) := fun z =>
        if z.val = B' then last
        else if z.val = last.val then ⟨B', Nat.lt_succ_self B'⟩
        else z
      have hswap_last : swap ⟨B', Nat.lt_succ_self B'⟩ = last := by
        dsimp [swap]
        simp
      have hinv : ∀ z : Fin (B' + 1), swap (swap z) = z := by
        intro z
        dsimp [swap]
        cases Nat.decEq z.val B' with
        | isTrue hz =>
          simp only [hz, ite_true]
          cases Nat.decEq last.val B' with
          | isTrue hl =>
            simp only [hl, ite_true]
            exact Fin.ext (hl.trans hz.symm)
          | isFalse hl =>
            simp only [hl, ite_false]
            exact Fin.ext hz.symm
        | isFalse hz =>
          simp only [hz, ite_false]
          cases Nat.decEq z.val last.val with
          | isTrue hzl =>
            simp only [hzl, ite_true]
            exact Fin.ext hzl.symm
          | isFalse hzl =>
            simp only [hzl, ite_false, hz]
      have hswap_inj : ∀ u v : Fin (B' + 1), swap u = swap v -> u = v := by
        intro u v huv
        have := congrArg swap huv
        rw [hinv u, hinv v] at this
        exact this
      let g : Fin A -> Fin B' := fun x =>
        let z := swap (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        if hz : z.val < B' then ⟨z.val, hz⟩ else ⟨0, by omega⟩
      have hlt' : A < B' := by omega
      rcases pigeonhole_missing g hlt' with ⟨y', hy'⟩
      refine ⟨swap ⟨y'.val, Nat.lt_succ_of_lt y'.isLt⟩, ?_⟩
      intro x hx
      cases Nat.decLt x.val A with
      | isTrue hxa =>
        have hfx : f ⟨x.val, Nat.lt_succ_of_lt hxa⟩ = swap ⟨y'.val, Nat.lt_succ_of_lt y'.isLt⟩ := hx
        have hswap_eq : swap (f ⟨x.val, Nat.lt_succ_of_lt hxa⟩) = ⟨y'.val, Nat.lt_succ_of_lt y'.isLt⟩ := by
          rw [hfx, hinv]
        have hg : g ⟨x.val, hxa⟩ = y' := by
          dsimp [g]
          have hglt : (swap (f ⟨x.val, Nat.lt_succ_of_lt hxa⟩)).val < B' := by
            rw [hswap_eq]; exact y'.isLt
          rw [dif_pos hglt]
          apply Fin.ext
          change (swap (f ⟨x.val, Nat.lt_succ_of_lt hxa⟩)).val = y'.val
          rw [hswap_eq]
        exact hy' ⟨x.val, hxa⟩ hg
      | isFalse hxa =>
        have hxeq : x = ⟨A, Nat.lt_succ_self A⟩ := by
          cases x with
          | mk xv hxv =>
            have : xv = A := Nat.le_antisymm (Nat.le_of_lt_succ hxv) (Nat.le_of_not_lt hxa)
            subst this
            rfl
        rw [hxeq] at hx
        have hne : swap ⟨y'.val, Nat.lt_succ_of_lt y'.isLt⟩ ≠ swap ⟨B', Nat.lt_succ_self B'⟩ := by
          intro heq
          have := hswap_inj _ _ heq
          have hv : y'.val = B' := congrArg Fin.val this
          omega
        rw [hswap_last] at hne
        exact hne hx.symm

private def decodeGate (k : Nat) (r : Nat) : Gate k :=
  if r = 0 then Gate.const false
  else if r = 1 then Gate.const true
  else if h1 : r - 2 < k then Gate.not ⟨r - 2, h1⟩
  else if h2 : r - (2 + k) < k * k then
    let q := r - (2 + k)
    if hk : 0 < k then
      Gate.and ⟨q / k, Nat.div_lt_of_lt_mul h2⟩ ⟨q % k, Nat.mod_lt q hk⟩
    else Gate.const false
  else if h3 : r - (2 + k + k * k) < k * k then
    let q := r - (2 + k + k * k)
    if hk : 0 < k then
      Gate.or ⟨q / k, Nat.div_lt_of_lt_mul h3⟩ ⟨q % k, Nat.mod_lt q hk⟩
    else Gate.const false
  else Gate.const false

private theorem decodeGate_surj (k : Nat) (g : Gate k) :
    ∃ r : Nat, r < gateBound k ∧ decodeGate k r = g := by
  cases g with
  | const b =>
    cases b with
    | false =>
      refine ⟨0, by dsimp [gateBound]; omega, by dsimp [decodeGate]⟩
    | true =>
      refine ⟨1, by dsimp [gateBound]; omega, by dsimp [decodeGate]⟩
  | not i =>
    refine ⟨2 + i.val, by dsimp [gateBound]; have := i.isLt; omega, ?_⟩
    dsimp [decodeGate]
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val - 2 < k := by have := i.isLt; omega
    simp only [h0, h1, ite_false, h2, dite_true]
    congr 1
    cases i; dsimp; simp
  | and i j =>
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hq_lt : i.val * k + j.val < k * k := by
      have hi : i.val + 1 ≤ k := i.isLt
      have hmul : (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
      rw [Nat.succ_mul] at hmul
      have hj := j.isLt
      omega
    refine ⟨2 + k + (i.val * k + j.val), by dsimp [gateBound]; omega, ?_⟩
    dsimp [decodeGate]
    have h0 : ¬ (2 + k + (i.val * k + j.val) = 0) := by omega
    have h1 : ¬ (2 + k + (i.val * k + j.val) = 1) := by omega
    have h2 : ¬ (2 + k + (i.val * k + j.val) - 2 < k) := by omega
    have hsub : 2 + k + (i.val * k + j.val) - (2 + k) = i.val * k + j.val := by omega
    have h3 : 2 + k + (i.val * k + j.val) - (2 + k) < k * k := by omega
    simp only [h0, h1, ite_false, h2, dite_false, h3, dite_true, hk]
    have hdiv : (2 + k + (i.val * k + j.val) - (2 + k)) / k = i.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (2 + k + (i.val * k + j.val) - (2 + k)) % k = j.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  | or i j =>
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hq_lt : i.val * k + j.val < k * k := by
      have hi : i.val + 1 ≤ k := i.isLt
      have hmul : (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
      rw [Nat.succ_mul] at hmul
      have hj := j.isLt
      omega
    refine ⟨2 + k + k * k + (i.val * k + j.val), by dsimp [gateBound]; omega, ?_⟩
    dsimp [decodeGate]
    have h0 : ¬ (2 + k + k * k + (i.val * k + j.val) = 0) := by omega
    have h1 : ¬ (2 + k + k * k + (i.val * k + j.val) = 1) := by omega
    have h2 : ¬ (2 + k + k * k + (i.val * k + j.val) - 2 < k) := by omega
    have h3 : ¬ (2 + k + k * k + (i.val * k + j.val) - (2 + k) < k * k) := by omega
    have hsub : 2 + k + k * k + (i.val * k + j.val) - (2 + k + k * k) = i.val * k + j.val := by omega
    have h4 : 2 + k + k * k + (i.val * k + j.val) - (2 + k + k * k) < k * k := by omega
    simp only [h0, h1, ite_false, h2, h3, dite_false, h4, dite_true, hk]
    have hdiv : (2 + k + k * k + (i.val * k + j.val) - (2 + k + k * k)) / k = i.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (2 + k + k * k + (i.val * k + j.val) - (2 + k + k * k)) % k = j.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

private theorem gateBound_pos (k : Nat) : 0 < gateBound k := by
  dsimp [gateBound]; omega

private theorem prodGateBounds_pos (n : Nat) : ∀ s : Nat, 0 < prodGateBounds n s
  | 0 => Nat.zero_lt_one
  | s + 1 => Nat.mul_pos (prodGateBounds_pos n s) (gateBound_pos (n + s))

private def decodeGates (n : Nat) : (s : Nat) -> Nat -> (t : Fin s) -> Gate (n + t.val)
  | 0, _, t => Fin.elim0 t
  | s + 1, r, t =>
    if h : t.val < s then
      decodeGates n s (r / gateBound (n + s)) ⟨t.val, h⟩
    else
      have heq : s = t.val := by have := t.isLt; omega
      cast (congrArg (fun m => Gate (n + m)) heq) (decodeGate (n + s) (r % gateBound (n + s)))

private theorem decodeGates_surj (n : Nat) :
    ∀ (s : Nat) (gs : (t : Fin s) -> Gate (n + t.val)),
      ∃ r : Nat, r < prodGateBounds n s ∧ decodeGates n s r = gs
  | 0, gs => ⟨0, Nat.zero_lt_one, funext fun t => Fin.elim0 t⟩
  | s + 1, gs => by
    let gsPrev : (t : Fin s) -> Gate (n + t.val) :=
      fun t => gs ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    let gLast : Gate (n + s) := gs ⟨s, Nat.lt_succ_self s⟩
    rcases decodeGates_surj n s gsPrev with ⟨r1, hr1, hdec1⟩
    rcases decodeGate_surj (n + s) gLast with ⟨r2, hr2, hdec2⟩
    let B := gateBound (n + s)
    have hBpos : 0 < B := gateBound_pos (n + s)
    have hbound : r1 * B + r2 < prodGateBounds n (s + 1) := by
      dsimp [prodGateBounds]
      have hle : r1 + 1 ≤ prodGateBounds n s := hr1
      have hmul : (r1 + 1) * B ≤ prodGateBounds n s * B := Nat.mul_le_mul_right B hle
      rw [Nat.succ_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr2 (r1 * B)) hmul
    refine ⟨r1 * B + r2, hbound, ?_⟩
    funext t
    dsimp [decodeGates]
    cases Nat.decLt t.val s with
    | isTrue ht =>
      simp only [ht, dite_true]
      have hdiv : (r1 * B + r2) / B = r1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr2, Nat.add_zero]
      rw [hdiv, hdec1]
    | isFalse ht =>
      simp only [ht, dite_false]
      have hmod : (r1 * B + r2) % B = r2 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
      rw [hmod, hdec2]
      have hteq : t.val = s := by have := t.isLt; omega
      cases t with
      | mk tv htv =>
        dsimp at hteq
        subst hteq
        rfl

private def decodeCircuit (n s : Nat) (r : Nat) : Option (Circuit n s) :=
  let P := prodGateBounds n s
  if h : r / P < n + s then
    some ⟨decodeGates n s (r % P), ⟨r / P, h⟩⟩
  else
    none

private theorem decodeCircuit_surj (n s : Nat) (c : Circuit n s) :
    ∃ r : Nat, r < circuitBound n s ∧ decodeCircuit n s r = some c := by
  rcases decodeGates_surj n s c.gates with ⟨rg, hrg, hdecg⟩
  let P := prodGateBounds n s
  have hPpos : 0 < P := prodGateBounds_pos n s
  have hbound : c.out.val * P + rg < circuitBound n s := by
    dsimp [circuitBound]
    have hle : c.out.val + 1 ≤ n + s := c.out.isLt
    have hmul : (c.out.val + 1) * P ≤ (n + s) * P := Nat.mul_le_mul_right P hle
    rw [Nat.succ_mul] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrg (c.out.val * P)) hmul
  refine ⟨c.out.val * P + rg, hbound, ?_⟩
  dsimp [decodeCircuit]
  have hdiv : (c.out.val * P + rg) / P = c.out.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hrg, Nat.add_zero]
  have hmod : (c.out.val * P + rg) % P = rg := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrg]
  have hout : (c.out.val * P + rg) / prodGateBounds n s < n + s := by
    change (c.out.val * P + rg) / P < n + s
    rw [hdiv]; exact c.out.isLt
  rw [dif_pos hout]
  congr 1
  cases c with
  | mk gates out =>
    dsimp at hdiv hmod hdecg ⊢
    congr 1
    · rw [hmod, hdecg]
    · exact Fin.ext hdiv

private theorem shannon_counting_lower_bound (n s : Nat)
    (hlt : circuitBound n s < 2 ^ (2 ^ n)) :
    ∃ f : TruthTable n, ¬ HasCircuitSizeLE f s := by
  have hpos : 0 < 2 ^ (2 ^ n) := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  let evalCode : Fin (circuitBound n s) -> Fin (2 ^ (2 ^ n)) := fun r =>
    match decodeCircuit n s r.val with
    | some c => ⟨encodeTruthTable (evalCircuit c), encodeTruthTable_lt n _⟩
    | none => ⟨0, hpos⟩
  rcases pigeonhole_missing evalCode hlt with ⟨y, hy⟩
  refine ⟨decodeTruthTable y.val, ?_⟩
  intro ⟨c, hc⟩
  rcases decodeCircuit_surj n s c with ⟨r, hr, hdec⟩
  have heq_f : evalCircuit c = decodeTruthTable y.val := funext hc
  have hcode : evalCode ⟨r, hr⟩ = y := by
    dsimp [evalCode]
    rw [hdec]
    dsimp
    rw [heq_f]
    exact Fin.ext (encodeTruthTable_decodeTruthTable n y.val y.isLt)
  exact hy ⟨r, hr⟩ hcode

/-! ### Part 3: Binary search correctness (Stages 1 & 2 of Kannan / MVW Lemma 2) -/

private theorem binSearchMaxStep_spec (oracle : Nat -> Bool)
    (hanti : ∀ a b, a ≤ b -> oracle b = true -> oracle a = true) :
    ∀ (fuel lo hi : Nat),
      lo ≤ hi ->
      hi < lo + 2 ^ fuel ->
      oracle lo = true ->
      oracle (hi + 1) = false ->
      let m := binSearchMaxStep oracle fuel lo hi
      lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ oracle (m + 1) = false
  | 0, lo, hi, hle, hlt, hlo, hhi => by
    have heq : lo = hi := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, hlo, hhi⟩
  | fuel + 1, lo, hi, hle, hlt, hlo, hhi => by
    dsimp [binSearchMaxStep]
    cases Nat.decLe hi lo with
    | isTrue hge =>
      simp only [hge, ite_true]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, hlo, hhi⟩
    | isFalse hge =>
      simp only [hge, ite_false]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      let mid := (lo + hi + 1) / 2
      cases hmid : oracle mid with
      | true =>
        have hle1 : mid ≤ hi := by omega
        have hlt1 : hi < mid + 2 ^ fuel := by omega
        have ih := binSearchMaxStep_spec oracle hanti fuel mid hi hle1 hlt1 hmid hhi
        exact ⟨Nat.le_trans (by omega) ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      | false =>
        have hle2 : lo ≤ mid - 1 := by omega
        have hlt2 : mid - 1 < lo + 2 ^ fuel := by omega
        have hmid_eq : mid - 1 + 1 = mid := by omega
        have hfalse : oracle (mid - 1 + 1) = false := by rw [hmid_eq]; exact hmid
        have ih := binSearchMaxStep_spec oracle hanti fuel lo (mid - 1) hle2 hlt2 hlo hfalse
        exact ⟨ih.1, Nat.le_trans ih.2.1 (by omega), ih.2.2.1, ih.2.2.2⟩

private theorem binSearchMinStep_spec (oracle : Nat -> Bool)
    (hmono : ∀ a b, a ≤ b -> oracle a = true -> oracle b = true) :
    ∀ (fuel lo hi : Nat),
      lo ≤ hi ->
      hi < lo + 2 ^ fuel ->
      oracle hi = true ->
      (∀ x, x < lo -> oracle x = false) ->
      let m := binSearchMinStep oracle fuel lo hi
      lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ (∀ x, x < m -> oracle x = false)
  | 0, lo, hi, hle, hlt, hhi, hlo => by
    have heq : lo = hi := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, hhi, hlo⟩
  | fuel + 1, lo, hi, hle, hlt, hhi, hlo => by
    dsimp [binSearchMinStep]
    cases Nat.decLe hi lo with
    | isTrue hge =>
      simp only [hge, ite_true]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, hhi, hlo⟩
    | isFalse hge =>
      simp only [hge, ite_false]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      let mid := (lo + hi) / 2
      cases hmid : oracle mid with
      | true =>
        have hle1 : lo ≤ mid := by omega
        have hlt1 : mid < lo + 2 ^ fuel := by omega
        have ih := binSearchMinStep_spec oracle hmono fuel lo mid hle1 hlt1 hmid hlo
        exact ⟨ih.1, Nat.le_trans ih.2.1 (by omega), ih.2.2.1, ih.2.2.2⟩
      | false =>
        have hle2 : mid + 1 ≤ hi := by omega
        have hlt2 : hi < mid + 1 + 2 ^ fuel := by omega
        have hfalse : ∀ x, x < mid + 1 -> oracle x = false := by
          intro x hx
          cases hox : oracle x with
          | false => rfl
          | true =>
            have hcontra : oracle mid = true := hmono x mid (by omega) hox
            rw [hmid] at hcontra
            cases hcontra
        have ih := binSearchMinStep_spec oracle hmono fuel (mid + 1) hi hle2 hlt2 hhi hfalse
        exact ⟨Nat.le_trans (by omega) ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩

/-! ### Part 4: End-to-end Kannan / MVW Lemma 2 synthesis -/

private theorem kannan_mvw_synthesis
    (n U fuelU : Nat) (comp : TruthTable n -> Nat)
    (oracleHard : Nat -> Bool) (oracleLex : Nat -> Nat -> Bool)
    (hU : ∀ g : TruthTable n, comp g ≤ U)
    (hfuelU : U < 2 ^ fuelU)
    (hHard : ∀ s : Nat, oracleHard s = true ↔ ∃ g : TruthTable n, s ≤ comp g)
    (hLex : ∀ s bound : Nat, oracleLex s bound = true ↔
      ∃ g : TruthTable n, encodeTruthTable g ≤ bound ∧ s ≤ comp g) :
    let sMax := binSearchMaxStep oracleHard fuelU 0 U
    let idxStar := binSearchMinStep (oracleLex sMax) (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
    let fStar : TruthTable n := decodeTruthTable idxStar
    comp fStar = sMax ∧
    (∀ g : TruthTable n, comp g ≤ sMax) ∧
    (∀ g : TruthTable n, comp g = sMax -> encodeTruthTable fStar ≤ encodeTruthTable g) ∧
    (∀ s : Nat, (∀ g : TruthTable n, comp g ≤ s ↔ HasCircuitSizeLE g s) ->
      circuitBound n s < 2 ^ (2 ^ n) -> ¬ HasCircuitSizeLE fStar s) := by
  have hanti : ∀ a b, a ≤ b -> oracleHard b = true -> oracleHard a = true := by
    intro a b hab hb
    rcases (hHard b).mp hb with ⟨g, hg⟩
    exact (hHard a).mpr ⟨g, Nat.le_trans hab hg⟩
  have h0 : oracleHard 0 = true :=
    (hHard 0).mpr ⟨fun _ => false, Nat.zero_le _⟩
  have hU1 : oracleHard (U + 1) = false := by
    cases h : oracleHard (U + 1) with
    | false => rfl
    | true =>
      rcases (hHard (U + 1)).mp h with ⟨g, hg⟩
      have := hU g
      omega
  have hStage1 := binSearchMaxStep_spec oracleHard hanti fuelU 0 U (Nat.zero_le U) (by omega) h0 hU1
  dsimp only at hStage1
  let sMax := binSearchMaxStep oracleHard fuelU 0 U
  have hmax : ∀ g : TruthTable n, comp g ≤ sMax := by
    intro g
    cases Nat.decLe (comp g) sMax with
    | isTrue hle => exact hle
    | isFalse hgt =>
      have ht : oracleHard (sMax + 1) = true := (hHard (sMax + 1)).mpr ⟨g, by omega⟩
      rw [hStage1.2.2.2] at ht
      cases ht
  have hmono : ∀ a b, a ≤ b -> oracleLex sMax a = true -> oracleLex sMax b = true := by
    intro a b hab ha
    rcases (hLex sMax a).mp ha with ⟨g, hga, hgc⟩
    exact (hLex sMax b).mpr ⟨g, Nat.le_trans hga hab, hgc⟩
  have h2pos : 0 < 2 ^ (2 ^ n) := Nat.pow_pos (by decide)
  have hhi_true : oracleLex sMax (2 ^ (2 ^ n) - 1) = true := by
    rcases (hHard sMax).mp hStage1.2.2.1 with ⟨g, hg⟩
    have hlt := encodeTruthTable_lt n g
    exact (hLex sMax (2 ^ (2 ^ n) - 1)).mpr ⟨g, by omega, hg⟩
  have hStage2 :=
    binSearchMinStep_spec (oracleLex sMax) hmono (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
      (Nat.zero_le _) (by omega) hhi_true (fun x hx => by omega)
  dsimp only at hStage2
  let idxStar := binSearchMinStep (oracleLex sMax) (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
  have hidx_lt : idxStar < 2 ^ (2 ^ n) := by omega
  rcases (hLex sMax idxStar).mp hStage2.2.2.1 with ⟨gStar, hgLe, hgComp⟩
  have hgEq : encodeTruthTable gStar = idxStar := by
    cases Nat.decLt (encodeTruthTable gStar) idxStar with
    | isTrue hlt =>
      have ht : oracleLex sMax (encodeTruthTable gStar) = true :=
        (hLex sMax (encodeTruthTable gStar)).mpr ⟨gStar, Nat.le_refl _, hgComp⟩
      have hf := hStage2.2.2.2 (encodeTruthTable gStar) hlt
      rw [hf] at ht
      cases ht
    | isFalse hge => omega
  have hfStar_eq : decodeTruthTable (n := n) idxStar = gStar := by
    rw [← hgEq]
    exact decodeTruthTable_encodeTruthTable n gStar
  have hcomp_star : comp (decodeTruthTable idxStar) = sMax := by
    rw [hfStar_eq]
    have := hmax gStar
    omega
  have hlex_min : ∀ g : TruthTable n, comp g = sMax ->
      encodeTruthTable (decodeTruthTable (n := n) idxStar) ≤ encodeTruthTable g := by
    intro g hg
    rw [encodeTruthTable_decodeTruthTable n idxStar hidx_lt]
    cases Nat.decLe idxStar (encodeTruthTable g) with
    | isTrue hle => exact hle
    | isFalse hgt =>
      have ht : oracleLex sMax (encodeTruthTable g) = true :=
        (hLex sMax (encodeTruthTable g)).mpr ⟨g, Nat.le_refl _, by omega⟩
      have hf := hStage2.2.2.2 (encodeTruthTable g) (by omega)
      rw [hf] at ht
      cases ht
  refine ⟨hcomp_star, hmax, hlex_min, ?_⟩
  intro s hchar hbound hhas
  rcases shannon_counting_lower_bound n s hbound with ⟨gHard, hgHard⟩
  have hgt : s < comp gHard := by
    cases Nat.decLe (comp gHard) s with
    | isTrue hle => exact False.elim (hgHard ((hchar gHard).mp hle))
    | isFalse hgt => omega
  have hle_star : comp (decodeTruthTable idxStar) ≤ s := (hchar _).mpr hhas
  have hle_max := hmax gHard
  omega

/-! ### Part 5: Concrete n = 2 XOR circuit witnesses -/

private theorem xor2_not_size_zero : ¬ HasCircuitSizeLE xor2 0 := by
  intro ⟨c, hc⟩
  cases hout : c.out with
  | mk ov hov =>
    cases ov with
    | zero =>
      let x : Fin 2 -> Bool := fun i => decide (i.val = 1)
      have hx := hc x
      dsimp [evalCircuit, evalPrefix, xor2] at hx
      rw [hout] at hx
      dsimp [x] at hx
      cases hx
    | succ ov' =>
      cases ov' with
      | zero =>
        let x : Fin 2 -> Bool := fun i => decide (i.val = 0)
        have hx := hc x
        dsimp [evalCircuit, evalPrefix, xor2] at hx
        rw [hout] at hx
        dsimp [x] at hx
        cases hx
      | succ _ => omega

private theorem xor2Circuit_computes_xor2 : Computes xor2Circuit xor2 := by
  intro x
  let b0 := x ⟨0, by decide⟩
  let b1 := x ⟨1, by decide⟩
  have hx : x = fun i : Fin 2 => if i.val = 0 then b0 else b1 := by
    funext i
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ _ => omega
  rw [hx]
  cases b0 <;> cases b1 <;> decide

theorem main_proof :
    (∀ (n : Nat) (f : TruthTable n),
      encodeTruthTable f < 2 ^ (2 ^ n) ∧ decodeTruthTable (encodeTruthTable f) = f) ∧
    (∀ (n : Nat) (m : Nat), m < 2 ^ (2 ^ n) ->
      encodeTruthTable (decodeTruthTable (n := n) m) = m) ∧
    (∀ (n s : Nat), circuitBound n s < 2 ^ (2 ^ n) ->
      ∃ f : TruthTable n, ¬ HasCircuitSizeLE f s) ∧
    (∀ (oracle : Nat -> Bool) (fuel lo hi : Nat),
      (∀ a b, a ≤ b -> oracle b = true -> oracle a = true) ->
      lo ≤ hi ->
      hi < lo + 2 ^ fuel ->
      oracle lo = true ->
      oracle (hi + 1) = false ->
      let m := binSearchMaxStep oracle fuel lo hi
      lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ oracle (m + 1) = false) ∧
    (∀ (oracle : Nat -> Bool) (fuel lo hi : Nat),
      (∀ a b, a ≤ b -> oracle a = true -> oracle b = true) ->
      lo ≤ hi ->
      hi < lo + 2 ^ fuel ->
      oracle hi = true ->
      (∀ x, x < lo -> oracle x = false) ->
      let m := binSearchMinStep oracle fuel lo hi
      lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ (∀ x, x < m -> oracle x = false)) ∧
    (∀ (n U fuelU : Nat) (comp : TruthTable n -> Nat)
        (oracleHard : Nat -> Bool) (oracleLex : Nat -> Nat -> Bool),
      (∀ g : TruthTable n, comp g ≤ U) ->
      U < 2 ^ fuelU ->
      (∀ s : Nat, oracleHard s = true ↔ ∃ g : TruthTable n, s ≤ comp g) ->
      (∀ s bound : Nat, oracleLex s bound = true ↔
        ∃ g : TruthTable n, encodeTruthTable g ≤ bound ∧ s ≤ comp g) ->
      let sMax := binSearchMaxStep oracleHard fuelU 0 U
      let idxStar := binSearchMinStep (oracleLex sMax) (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
      let fStar : TruthTable n := decodeTruthTable idxStar
      comp fStar = sMax ∧
      (∀ g : TruthTable n, comp g ≤ sMax) ∧
      (∀ g : TruthTable n, comp g = sMax -> encodeTruthTable fStar ≤ encodeTruthTable g) ∧
      (∀ s : Nat, (∀ g : TruthTable n, comp g ≤ s ↔ HasCircuitSizeLE g s) ->
        circuitBound n s < 2 ^ (2 ^ n) -> ¬ HasCircuitSizeLE fStar s)) ∧
    (¬ HasCircuitSizeLE xor2 0 ∧ Computes xor2Circuit xor2) :=
  ⟨fun n f => ⟨encodeTruthTable_lt n f, decodeTruthTable_encodeTruthTable n f⟩,
   encodeTruthTable_decodeTruthTable,
   shannon_counting_lower_bound,
   fun oracle fuel lo hi hanti => binSearchMaxStep_spec oracle hanti fuel lo hi,
   fun oracle fuel lo hi hmono => binSearchMinStep_spec oracle hmono fuel lo hi,
   kannan_mvw_synthesis,
   ⟨xor2_not_size_zero, xor2Circuit_computes_xor2⟩⟩

end OMA.P_mo_57828

theorem OMA.solution : type_of% @OMA.S_mo_57828.main :=
  OMA.P_mo_57828.main_proof
