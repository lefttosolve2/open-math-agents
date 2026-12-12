import OMAStatements.S_mo_245670

/-!
# Proof of Hasse Principle for H^2 of Maximal Tori (MathOverflow 245670)

100% constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_245670.main` with zero extra imports.
-/

namespace OMA.P_mo_245670

open OMA.S_mo_245670

/-! ## Section 1: Finite Integer Sums and Bijection Invariance -/

private def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

private theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumFinInt_zero {n : Nat} : sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, ih, Int.add_zero]

private theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, ih]
    omega

private theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, ih]
    omega

private theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih =>
    simp only [sumFinInt, ih, Int.mul_add]

private theorem sumFinInt_const {n : Nat} (c : Int) :
    sumFinInt (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih =>
    simp only [sumFinInt, ih]
    change (k : Int) * c + c = ((k : Int) + 1) * c
    rw [Int.add_mul, Int.one_mul]

private theorem sumFinInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
      sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    exact sumFinInt_zero.symm
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i j => f i.castSucc j), ← sumFinInt_add]

private theorem sumFinInt_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFinInt (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFinInt]
    by_cases h : Fin.last k = a
    · subst h
      have h0 : sumFinInt (fun i : Fin k => if i.castSucc = Fin.last k then f i.castSucc else 0) = 0 := by
        trans (sumFinInt (fun _ : Fin k => (0 : Int)))
        · apply sumFinInt_congr; intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp [hne]
        · exact sumFinInt_zero
      rw [h0, Int.zero_add, if_pos rfl]
    · have hlt : a.val < k := by
        have := a.isLt
        have hne : a.val ≠ k := fun hv => h (Fin.ext hv.symm)
        omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha : a'.castSucc = a := Fin.ext rfl
      have h1 : sumFinInt (fun i : Fin k => if i.castSucc = a then f i.castSucc else 0) =
          sumFinInt (fun i : Fin k => if i = a' then f i.castSucc else 0) :=
        sumFinInt_congr (fun i => by
          by_cases hi : i = a'
          · subst hi; simp [ha]
          · have hne : i.castSucc ≠ a := by
              intro heq; apply hi; apply Fin.ext
              have := congrArg Fin.val heq
              simpa [a'] using this
            simp [hi, hne])
      rw [h1, ih a' (fun i => f i.castSucc), if_neg h, Int.add_zero, ha]

private theorem sumFinInt_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFinInt (fun i => if a = i then f i else 0) = f a := by
  have h1 : sumFinInt (fun i => if a = i then f i else 0) =
      sumFinInt (fun i => if i = a then f i else 0) :=
    sumFinInt_congr (fun i => by
      by_cases h : a = i
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)])
  rw [h1]
  exact sumFinInt_ite_eq a f

private theorem sumFinInt_bij {n : Nat} (e e_inv : Fin n → Fin n)
    (hl : ∀ i, e_inv (e i) = i) (hr : ∀ i, e (e_inv i) = i) (f : Fin n → Int) :
    sumFinInt (fun i => f (e i)) = sumFinInt f := by
  have h1 : sumFinInt (fun i => f (e i)) =
      sumFinInt (fun i => sumFinInt (fun j => if e i = j then f j else 0)) :=
    sumFinInt_congr (fun i => (sumFinInt_ite_eq' (e i) f).symm)
  rw [h1, sumFinInt_swap]
  have h2 : sumFinInt (fun j => sumFinInt (fun i => if e i = j then f j else 0)) =
      sumFinInt (fun j => sumFinInt (fun i => if i = e_inv j then f j else 0)) :=
    sumFinInt_congr (fun j => sumFinInt_congr (fun i => by
      by_cases h : e i = j
      · have h' : i = e_inv j := by rw [← h, hl i]
        rw [if_pos h, if_pos h']
      · have h' : i ≠ e_inv j := by
          intro heq; apply h; rw [heq, hr j]
        rw [if_neg h, if_neg h']))
  rw [h2]
  exact sumFinInt_congr (fun j => sumFinInt_ite_eq (e_inv j) (fun _ => f j))

/-! ## Section 2: Finite Group and Action Helpers -/

private theorem finGroup_inv_inv {N : Nat} (G : FinGroup N) (a : Fin N) :
    G.inv (G.inv a) = a := by
  calc G.inv (G.inv a)
      = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.inv_mul]
    _ = a := G.one_mul a

private theorem finGroup_inv_mul_eq {N : Nat} (G : FinGroup N) (a b : Fin N) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  calc G.inv (G.mul a b)
      = G.mul (G.inv (G.mul a b)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.mul a b)) (G.mul a (G.inv a)) := by rw [G.mul_inv]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a G.one) (G.inv a)) := by rw [G.mul_one]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a (G.mul b (G.inv b))) (G.inv a)) := by
        rw [G.mul_inv]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul (G.mul a b) (G.inv b)) (G.inv a)) := by
        rw [G.mul_assoc a b (G.inv b)]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by
        rw [G.mul_assoc (G.mul a b) (G.inv b) (G.inv a)]
    _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
        (G.mul_assoc _ _ _).symm
    _ = G.mul G.one (G.mul (G.inv b) (G.inv a)) := by rw [G.inv_mul]
    _ = G.mul (G.inv b) (G.inv a) := G.one_mul _

private theorem sumFinInt_mul_left_group {N : Nat} (G : FinGroup N) (g : Fin N) (f : Fin N → Int) :
    sumFinInt (fun h => f (G.mul g h)) = sumFinInt f :=
  sumFinInt_bij (G.mul g) (G.mul (G.inv g))
    (fun h => by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
    (fun h => by rw [← G.mul_assoc, G.mul_inv, G.one_mul])
    f

private theorem int_mul_cancel_pos {N : Nat} (hN : 0 < N) {a b : Int}
    (h : (N : Int) * a = (N : Int) * b) : a = b := by
  have hdiff : (N : Int) * (a - b) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  have hne : (N : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.1 hdiff with h1 | h2
  · exact absurd h1 hne
  · omega

private theorem int_ediv_mul_of_dvd {d a : Int} (hd : 0 < d) (hdvd : ∃ q : Int, a = d * q) :
    d * (a / d) = a := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Int.mul_ediv_cancel_left q (by omega)]

/-! ## Section 3: Part 1 — Rank-1 Tori (`Z_eps`) -/

private def findFin {N : Nat} (p : Fin N → Bool) : Option { g : Fin N // p g = true } :=
  match N with
  | 0 => none
  | k + 1 =>
    if h : p (Fin.last k) = true then
      some ⟨Fin.last k, h⟩
    else
      match findFin (fun i : Fin k => p i.castSucc) with
      | some ⟨i, hi⟩ => some ⟨i.castSucc, hi⟩
      | none => none

private theorem findFin_none_iff {N : Nat} (p : Fin N → Bool)
    (h : findFin p = none) : ∀ g : Fin N, p g = false := by
  induction N with
  | zero => intro g; exact Fin.elim0 g
  | succ k ih =>
    unfold findFin at h
    split at h
    · cases h
    · rename_i hlast
      cases hrec : findFin (fun i : Fin k => p i.castSucc) with
      | some x => rw [hrec] at h; cases h
      | none =>
        have hall := ih (fun i : Fin k => p i.castSucc) hrec
        intro g
        by_cases hg : g.val = k
        · have : g = Fin.last k := Fin.ext hg
          rw [this]
          cases hpl : p (Fin.last k)
          · rfl
          · exact absurd hpl hlast
        · have hlt : g.val < k := by have := g.isLt; omega
          let g' : Fin k := ⟨g.val, hlt⟩
          have : g'.castSucc = g := Fin.ext rfl
          rw [← this]
          exact hall g'

private theorem rank1_vanish_on_ker {N : Nat} {G : FinGroup N} {eps : SignChar G}
    {f : Fin N → Int} (hcoc : IsCocycle1 eps f) {g : Fin N} (hg : eps.val g = 1) :
    f g = 0 := by
  let S := sumFinInt f
  have hsum : S = (N : Int) * f g + eps.val g * S := by
    calc S = sumFinInt (fun h => f (G.mul g h)) := (sumFinInt_mul_left_group G g f).symm
      _ = sumFinInt (fun h => f g + eps.val g * f h) := sumFinInt_congr (fun h => hcoc g h)
      _ = sumFinInt (fun _ => f g) + sumFinInt (fun h => eps.val g * f h) := sumFinInt_add _ _
      _ = (N : Int) * f g + eps.val g * S := by rw [sumFinInt_const, sumFinInt_mul_left]
  rw [hg, Int.one_mul] at hsum
  have h0 : (N : Int) * f g = (N : Int) * 0 := by omega
  exact int_mul_cancel_pos G.pos h0

private theorem rank1_const_on_neg {N : Nat} {G : FinGroup N} {eps : SignChar G}
    {f : Fin N → Int} (hcoc : IsCocycle1 eps f) {g h : Fin N}
    (hg : eps.val g = -1) (hh : eps.val h = -1) : f g = f h := by
  have hinv : eps.val (G.inv g) = -1 := by
    have h1 := eps.map_mul (G.inv g) g
    rw [G.inv_mul, eps.map_one, hg] at h1
    omega
  have hprod : eps.val (G.mul (G.inv g) h) = 1 := by
    rw [eps.map_mul, hinv, hh]
    rfl
  have hf0 : f (G.mul (G.inv g) h) = 0 := rank1_vanish_on_ker hcoc hprod
  have hgh : G.mul g (G.mul (G.inv g) h) = h := by
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  have hc := hcoc g (G.mul (G.inv g) h)
  rw [hgh, hf0, Int.mul_zero, Int.add_zero] at hc
  exact hc.symm

private theorem rank1_sha_zero {N : Nat} {G : FinGroup N} {eps : SignChar G}
    {f : Fin N → Int} (hcoc : IsCocycle1 eps f) (hloc : IsLocallyTrivial1 eps f) :
    IsCoboundary1 eps f := by
  cases hfind : findFin (fun g => decide (eps.val g = -1)) with
  | none =>
    have hall := findFin_none_iff _ hfind
    refine ⟨0, fun g => ?_⟩
    have hne : eps.val g ≠ -1 := by
      have hfg := hall g
      intro heq
      rw [heq] at hfg
      simp at hfg
    have h1 : eps.val g = 1 := by
      rcases eps.is_pm g with h | h
      · exact h
      · exact absurd h hne
    rw [rank1_vanish_on_ker hcoc h1, h1]
    omega
  | some p =>
    rcases p with ⟨tau, htau_b⟩
    have htau : eps.val tau = -1 := of_decide_eq_true htau_b
    rcases hloc tau with ⟨m, hm⟩
    refine ⟨m, fun g => ?_⟩
    rcases eps.is_pm g with hg1 | hgneg
    · rw [rank1_vanish_on_ker hcoc hg1, hg1]
      omega
    · rw [rank1_const_on_neg hcoc hgneg htau, hm, hgneg, htau]

/-! ## Section 4: Part 2 — Signed-Permutation Actions `W(B_n)` (`Sp_{2n}, SO_{2n+1}, SO_{2n}`) -/

private theorem signedAct_perm_inv_mul {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (g : Fin N) (i : Fin n) : A.perm (G.inv g) (A.perm g i) = i := by
  rw [← A.perm_mul, G.inv_mul, A.perm_one]

private theorem signedAct_perm_mul_inv {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (g : Fin N) (i : Fin n) : A.perm g (A.perm (G.inv g) i) = i := by
  rw [← A.perm_mul, G.mul_inv, A.perm_one]

private def hasSignFlipBool {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) : Bool :=
  (findFin (fun g : Fin N => decide (A.perm g i = i ∧ A.sgn g i = -1))).isSome

private theorem hasSignFlipBool_true_iff {N n : Nat} {G : FinGroup N}
    (A : SignedPermAction G n) (i : Fin n) :
    hasSignFlipBool A i = true ↔ ∃ g : Fin N, A.perm g i = i ∧ A.sgn g i = -1 := by
  unfold hasSignFlipBool
  cases h : findFin (fun g : Fin N => decide (A.perm g i = i ∧ A.sgn g i = -1)) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    have hall := findFin_none_iff _ h
    intro g hgh
    have hf := hall g
    rw [decide_eq_true hgh] at hf
    cases hf
  | some p =>
    rcases p with ⟨g, hg⟩
    simp only [Option.isSome_some, true_iff]
    exact ⟨g, of_decide_eq_true hg⟩

private theorem hasSignFlip_orbit_inv {N n : Nat} {G : FinGroup N}
    (A : SignedPermAction G n) (h : Fin N) (i : Fin n) :
    hasSignFlipBool A (A.perm h i) = hasSignFlipBool A i := by
  have hdir : ∀ (u : Fin N) (x : Fin n),
      (∃ g : Fin N, A.perm g x = x ∧ A.sgn g x = -1) →
      (∃ g' : Fin N, A.perm g' (A.perm u x) = A.perm u x ∧ A.sgn g' (A.perm u x) = -1) := by
    intro u x ⟨g, hpg, hsg⟩
    let g' := G.mul (G.mul u g) (G.inv u)
    refine ⟨g', ?_, ?_⟩
    · simp only [g']
      rw [A.perm_mul, A.perm_mul, signedAct_perm_inv_mul, hpg]
    · simp only [g']
      have h1 := A.sgn_mul (G.mul u g) (G.inv u) (A.perm u x)
      have h2 := A.sgn_mul u g (A.perm u x)
      have hinv1 : A.perm (G.inv (G.mul u g)) (A.perm u x) = x := by
        rw [finGroup_inv_mul_eq, A.perm_mul, signedAct_perm_inv_mul]
        have : A.perm (G.inv g) (A.perm g x) = x := signedAct_perm_inv_mul A g x
        rw [hpg] at this
        exact this
      have hinv2 : A.perm (G.inv u) (A.perm u x) = x := signedAct_perm_inv_mul A u x
      rw [hinv1, h2, hinv2, hsg] at h1
      have hprod : A.sgn u (A.perm u x) * A.sgn (G.inv u) x = 1 := by
        have h3 := A.sgn_mul u (G.inv u) (A.perm u x)
        rw [G.mul_inv, A.sgn_one, hinv2] at h3
        exact h3.symm
      rw [h1]
      have : A.sgn u (A.perm u x) * (-1) * A.sgn (G.inv u) x =
          -(A.sgn u (A.perm u x) * A.sgn (G.inv u) x) := by
        rcases A.sgn_pm u (A.perm u x) with ha | ha <;>
        rcases A.sgn_pm (G.inv u) x with hb | hb <;> rw [ha, hb] <;> rfl
      rw [this, hprod]
  cases hb1 : hasSignFlipBool A (A.perm h i) <;> cases hb2 : hasSignFlipBool A i
  · rfl
  · exfalso
    have hex := (hasSignFlipBool_true_iff A i).1 hb2
    have hex' := hdir h i hex
    have ht := (hasSignFlipBool_true_iff A (A.perm h i)).2 hex'
    rw [hb1] at ht; cases ht
  · exfalso
    have hex := (hasSignFlipBool_true_iff A (A.perm h i)).1 hb1
    have hex' := hdir (G.inv h) (A.perm h i) hex
    rw [signedAct_perm_inv_mul] at hex'
    have ht := (hasSignFlipBool_true_iff A i).2 hex'
    rw [hb2] at ht; cases ht
  · rfl

/-- Constructive reachability check: does `i` lie in the `G`-orbit of `k`? -/
private def inOrbitBool {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (k i : Fin n) : Bool :=
  (findFin (fun g : Fin N => decide (A.perm g k = i))).isSome

private theorem inOrbitBool_true_iff {N n : Nat} {G : FinGroup N}
    (A : SignedPermAction G n) (k i : Fin n) :
    inOrbitBool A k i = true ↔ ∃ g : Fin N, A.perm g k = i := by
  unfold inOrbitBool
  cases h : findFin (fun g : Fin N => decide (A.perm g k = i)) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    have hall := findFin_none_iff _ h
    intro g hg
    have hf := hall g
    rw [decide_eq_true hg] at hf
    cases hf
  | some p =>
    rcases p with ⟨g, hg⟩
    simp only [Option.isSome_some, true_iff]
    exact ⟨g, of_decide_eq_true hg⟩

/-- Canonical minimum element of the `G`-orbit of `i` in `Fin n`. -/
private def minOrbitAux {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) : (m : Nat) → m ≤ n → Fin n
  | 0, _ => i
  | m + 1, hm =>
    let prev := minOrbitAux A i m (by omega)
    let cand : Fin n := ⟨m, hm⟩
    if inOrbitBool A cand i && cand.val < prev.val then cand else prev

private theorem minOrbitAux_spec {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) (m : Nat) (hm : m ≤ n) :
    (inOrbitBool A (minOrbitAux A i m hm) i = true) ∧
    ((minOrbitAux A i m hm).val ≤ i.val) ∧
    (∀ k : Fin n, k.val < m → inOrbitBool A k i = true → (minOrbitAux A i m hm).val ≤ k.val) := by
  induction m with
  | zero =>
    refine ⟨(inOrbitBool_true_iff A i i).2 ⟨G.one, A.perm_one i⟩, Nat.le_refl _, ?_⟩
    intro k hk; omega
  | succ m' ih =>
    rcases ih (by omega) with ⟨hmem, hlei, hmin⟩
    simp only [minOrbitAux]
    let cand : Fin n := ⟨m', hm⟩
    by_cases hcond : (inOrbitBool A cand i && decide (cand.val < (minOrbitAux A i m' (by omega)).val)) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨hcond.1, by omega, ?_⟩
      intro k hk hkin
      by_cases hkm : k.val < m'
      · have := hmin k hkm hkin; omega
      · change m' ≤ k.val; omega
    · rw [if_neg hcond]
      refine ⟨hmem, hlei, ?_⟩
      intro k hk hkin
      by_cases hkm : k.val < m'
      · exact hmin k hkm hkin
      · have hkeq : k = cand := Fin.ext (by change k.val = m'; omega)
        rw [hkeq] at hkin
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
        have hge := hcond hkin
        rw [hkeq]; omega

private def minOrbit {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) : Fin n :=
  minOrbitAux A i n (Nat.le_refl n)

private theorem minOrbit_inOrbit {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) : ∃ g : Fin N, A.perm g (minOrbit A i) = i :=
  (inOrbitBool_true_iff A (minOrbit A i) i).1 (minOrbitAux_spec A i n (Nat.le_refl n)).1

private theorem minOrbit_le {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i k : Fin n) (hk : ∃ g : Fin N, A.perm g k = i) :
    (minOrbit A i).val ≤ k.val :=
  (minOrbitAux_spec A i n (Nat.le_refl n)).2.2 k k.isLt ((inOrbitBool_true_iff A k i).2 hk)

private theorem minOrbit_perm_eq {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (g : Fin N) (i : Fin n) : minOrbit A (A.perm g i) = minOrbit A i := by
  apply Fin.ext
  have h1 : (minOrbit A (A.perm g i)).val ≤ (minOrbit A i).val := by
    rcases minOrbit_inOrbit A i with ⟨h, hh⟩
    exact minOrbit_le A (A.perm g i) (minOrbit A i) ⟨G.mul g h, by rw [A.perm_mul, hh]⟩
  have h2 : (minOrbit A i).val ≤ (minOrbit A (A.perm g i)).val := by
    rcases minOrbit_inOrbit A (A.perm g i) with ⟨h, hh⟩
    exact minOrbit_le A i (minOrbit A (A.perm g i))
      ⟨G.mul (G.inv g) h, by rw [A.perm_mul, hh, signedAct_perm_inv_mul]⟩
  omega

/-- Constructive choice of sign from `minOrbit A i` to `i`. -/
private def orbitSign {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) : Int :=
  match findFin (fun g : Fin N => decide (A.perm g (minOrbit A i) = i)) with
  | some ⟨g, _⟩ => A.sgn g i
  | none => 1

private theorem orbitSign_spec {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (i : Fin n) : ∃ h : Fin N, A.perm h (minOrbit A i) = i ∧ orbitSign A i = A.sgn h i := by
  unfold orbitSign
  cases h : findFin (fun g : Fin N => decide (A.perm g (minOrbit A i) = i)) with
  | none =>
    exfalso
    rcases minOrbit_inOrbit A i with ⟨g, hg⟩
    have hf := findFin_none_iff _ h g
    rw [decide_eq_true hg] at hf
    cases hf
  | some p =>
    rcases p with ⟨g, hg⟩
    exact ⟨g, of_decide_eq_true hg, rfl⟩

private theorem sgn_unique_of_no_flip {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    {k i : Fin n} (hno : hasSignFlipBool A i = false) {h1 h2 : Fin N}
    (hh1 : A.perm h1 k = i) (hh2 : A.perm h2 k = i) :
    A.sgn h1 i = A.sgn h2 i := by
  let u := G.mul h1 (G.inv h2)
  have hpu : A.perm u i = i := by
    simp only [u]
    rw [A.perm_mul]
    have : A.perm (G.inv h2) i = k := by rw [← hh2, signedAct_perm_inv_mul]
    rw [this, hh1]
  have hsu : A.sgn u i = 1 := by
    rcases A.sgn_pm u i with h | h
    · exact h
    · exfalso
      have ht := (hasSignFlipBool_true_iff A i).2 ⟨u, hpu, h⟩
      rw [hno] at ht; cases ht
  have hmul := A.sgn_mul u h2 i
  have hug : G.mul u h2 = h1 := by
    simp only [u]
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  have hinvu : A.perm (G.inv u) i = i := by
    have := signedAct_perm_inv_mul A u i
    rw [hpu] at this
    exact this
  rw [hug, hsu, hinvu, Int.one_mul] at hmul
  exact hmul

private theorem orbitSign_mul {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    {i : Fin n} (hno : hasSignFlipBool A i = false) (g : Fin N) :
    orbitSign A i = A.sgn g i * orbitSign A (A.perm (G.inv g) i) := by
  let i' := A.perm (G.inv g) i
  rcases orbitSign_spec A i with ⟨h1, hh1, hs1⟩
  rcases orbitSign_spec A i' with ⟨h2, hh2, hs2⟩
  have hmin : minOrbit A i' = minOrbit A i := minOrbit_perm_eq A (G.inv g) i
  rw [hmin] at hh2
  have hgh2 : A.perm (G.mul g h2) (minOrbit A i) = i := by
    rw [A.perm_mul, hh2, signedAct_perm_mul_inv]
  have heq : A.sgn h1 i = A.sgn (G.mul g h2) i :=
    sgn_unique_of_no_flip A hno hh1 hgh2
  rw [hs1, hs2, heq, A.sgn_mul]

private theorem signed_sha_zero {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    {f : Fin N → Fin n → Int} (hcoc : IsSignedCocycle A f)
    (hloc : IsSignedLocallyTrivial A f) : IsSignedCoboundary A f := by
  let S : Fin n → Int := fun i => sumFinInt (fun h => f h i)
  have havg : ∀ g : Fin N, ∀ i : Fin n,
      (N : Int) * f g i = S i - A.sgn g i * S (A.perm (G.inv g) i) := by
    intro g i
    have h1 : S i = (N : Int) * f g i + A.sgn g i * S (A.perm (G.inv g) i) := by
      calc S i = sumFinInt (fun h => f (G.mul g h) i) :=
            (sumFinInt_mul_left_group G g (fun h => f h i)).symm
        _ = sumFinInt (fun h => f g i + A.sgn g i * f h (A.perm (G.inv g) i)) :=
            sumFinInt_congr (fun h => hcoc g h i)
        _ = sumFinInt (fun _ => f g i) +
            sumFinInt (fun h => A.sgn g i * f h (A.perm (G.inv g) i)) :=
            sumFinInt_add _ _
        _ = (N : Int) * f g i + A.sgn g i * S (A.perm (G.inv g) i) := by
            rw [sumFinInt_const, sumFinInt_mul_left]
    omega
  have hdvd_flip : ∀ i : Fin n, hasSignFlipBool A i = true → ∃ q : Int, S i = (N : Int) * q := by
    intro i hfl
    rcases (hasSignFlipBool_true_iff A i).1 hfl with ⟨g, hpg, hsg⟩
    have hinvg : A.perm (G.inv g) i = i := by
      have := signedAct_perm_inv_mul A g i
      rw [hpg] at this; exact this
    have ha := havg g i
    rw [hsg, hinvg] at ha
    rcases hloc g with ⟨mg, hmg⟩
    have hmgi := hmg i
    simp only [signedAct, hsg, hinvg] at hmgi
    refine ⟨-mg i, ?_⟩
    have : (N : Int) * ((-1) * mg i - mg i) = S i - (-1) * S i := by rw [← hmgi, ha]
    have h2 : 2 * S i = 2 * ((N : Int) * (-mg i)) := by
      have : (N : Int) * ((-1) * mg i - mg i) = -(2 * ((N : Int) * mg i)) := by
        have hsub : (-1 : Int) * mg i - mg i = -(2 * mg i) := by omega
        rw [hsub, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]
      have hneg : (N : Int) * (-mg i) = -((N : Int) * mg i) := Int.mul_neg _ _
      omega
    omega
  have hdvd_noflip : ∀ i : Fin n,
      ∃ q : Int, S i - orbitSign A i * S (minOrbit A i) = (N : Int) * q := by
    intro i
    rcases orbitSign_spec A i with ⟨h, hh, hs⟩
    have hinv : A.perm (G.inv h) i = minOrbit A i := by
      calc A.perm (G.inv h) i
          = A.perm (G.inv h) (A.perm h (minOrbit A i)) := by rw [hh]
        _ = minOrbit A i := signedAct_perm_inv_mul A h _
    have ha := havg h i
    rw [hinv, ← hs] at ha
    exact ⟨f h i, ha.symm⟩
  let m : Fin n → Int := fun i =>
    if hasSignFlipBool A i then -(S i / (N : Int))
    else -((S i - orbitSign A i * S (minOrbit A i)) / (N : Int))
  refine ⟨m, fun g i => ?_⟩
  let i' := A.perm (G.inv g) i
  have hNpos : (0 : Int) < (N : Int) := by have := G.pos; omega
  have hflip_eq : hasSignFlipBool A i' = hasSignFlipBool A i :=
    hasSignFlip_orbit_inv A (G.inv g) i
  apply int_mul_cancel_pos G.pos
  rw [havg g i]
  simp only [signedAct]
  change S i - A.sgn g i * S i' = (N : Int) * (A.sgn g i * m i' - m i)
  rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (N : Int) (A.sgn g i), Int.mul_assoc]
  cases hfl : hasSignFlipBool A i
  · -- No sign flip on this orbit
    have hfl' : hasSignFlipBool A i' = false := by rw [hflip_eq, hfl]
    simp only [m, hfl, hfl', Bool.false_eq_true, ↓reduceIte, Int.mul_neg]
    rw [int_ediv_mul_of_dvd hNpos (hdvd_noflip i), int_ediv_mul_of_dvd hNpos (hdvd_noflip i')]
    have hmin : minOrbit A i' = minOrbit A i := minOrbit_perm_eq A (G.inv g) i
    have hsgn := orbitSign_mul A hfl g
    rw [hmin]
    have hcancel : A.sgn g i * (orbitSign A i' * S (minOrbit A i)) =
        orbitSign A i * S (minOrbit A i) := by
      rw [← Int.mul_assoc, ← hsgn]
    rw [Int.mul_sub, hcancel]
    omega
  · -- Sign flip exists on this orbit
    have hfl' : hasSignFlipBool A i' = true := by rw [hflip_eq, hfl]
    simp only [m, hfl, hfl', ↓reduceIte, Int.mul_neg]
    rw [int_ediv_mul_of_dvd hNpos (hdvd_flip i hfl),
      int_ediv_mul_of_dvd hNpos (hdvd_flip i' hfl')]
    omega

/-! ## Section 5: Part 3 — `SL_n` (`X*(T_{SL_n}) = Z^n / Z*(1,...,1)`) -/

private theorem permAct_inv_mul {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (g : Fin N) (i : Fin n) : P.perm (G.inv g) (P.perm g i) = i := by
  rw [← P.perm_mul, G.inv_mul, P.perm_one]

private theorem permAct_mul_inv {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (g : Fin N) (i : Fin n) : P.perm g (P.perm (G.inv g) i) = i := by
  rw [← P.perm_mul, G.mul_inv, P.perm_one]

private theorem sumFinInt_perm {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (g : Fin N) (v : Fin n → Int) :
    sumFinInt (fun i => v (P.perm (G.inv g) i)) = sumFinInt v :=
  sumFinInt_bij (P.perm (G.inv g)) (P.perm g)
    (fun i => permAct_mul_inv P g i)
    (fun i => permAct_inv_mul P g i)
    v

private theorem sl_sha_zero {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    {f : Fin N → Fin n → Int} (hn : 1 ≤ n)
    (hcoc : IsSLCocycle P f) (hloc : IsSLLocallyTrivial P f) : IsSLCoboundary P f := by
  have hn_pos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn_pos⟩
  let c : Fin N → Fin N → Int := fun g h =>
    f (G.mul g h) i0 - f g i0 - permAct P g (f h) i0
  have hc_spec : ∀ g h : Fin N, ∀ i : Fin n,
      f (G.mul g h) i = f g i + permAct P g (f h) i + c g h := by
    intro g h i
    rcases hcoc g h with ⟨c', hc'⟩
    have hc0 := hc' i0
    have heq : c g h = c' := by simp only [c]; omega
    rw [heq]
    exact hc' i
  let S : Fin n → Int := fun i => sumFinInt (fun h => f h i)
  let C : Fin N → Int := fun g => sumFinInt (fun h => c g h)
  have havg : ∀ g : Fin N, ∀ i : Fin n,
      (N : Int) * f g i = S i - S (P.perm (G.inv g) i) - C g := by
    intro g i
    have h1 : S i = (N : Int) * f g i + S (P.perm (G.inv g) i) + C g := by
      calc S i = sumFinInt (fun h => f (G.mul g h) i) :=
            (sumFinInt_mul_left_group G g (fun h => f h i)).symm
        _ = sumFinInt (fun h => (f g i + permAct P g (f h) i) + c g h) :=
            sumFinInt_congr (fun h => hc_spec g h i)
        _ = sumFinInt (fun h => f g i + permAct P g (f h) i) + C g := sumFinInt_add _ _
        _ = (sumFinInt (fun _ => f g i) + S (P.perm (G.inv g) i)) + C g := by
            rw [sumFinInt_add]; rfl
        _ = (N : Int) * f g i + S (P.perm (G.inv g) i) + C g := by
            rw [sumFinInt_const]
    omega
  -- For every g, local triviality forces C g = -(N : Int) * d_g
  have hCg : ∀ g : Fin N, ∃ d : Int, C g = -((N : Int) * d) := by
    intro g
    rcases hloc g with ⟨mg, dg, hmg⟩
    have hsum_loc : sumFinInt (fun i => f g i) = (n : Int) * dg := by
      calc sumFinInt (fun i => f g i)
          = sumFinInt (fun i => (mg (P.perm (G.inv g) i) - mg i) + dg) :=
            sumFinInt_congr (fun i => hmg i)
        _ = sumFinInt (fun i => mg (P.perm (G.inv g) i) - mg i) + sumFinInt (fun _ => dg) :=
            sumFinInt_add _ _
        _ = (sumFinInt (fun i => mg (P.perm (G.inv g) i)) - sumFinInt mg) + (n : Int) * dg := by
            rw [sumFinInt_sub, sumFinInt_const]
        _ = (n : Int) * dg := by rw [sumFinInt_perm, Int.sub_self, Int.zero_add]
    have hsum_avg : (N : Int) * sumFinInt (fun i => f g i) = -((n : Int) * C g) := by
      calc (N : Int) * sumFinInt (fun i => f g i)
          = sumFinInt (fun i => (N : Int) * f g i) := (sumFinInt_mul_left _ _).symm
        _ = sumFinInt (fun i => (S i - S (P.perm (G.inv g) i)) - C g) :=
            sumFinInt_congr (fun i => havg g i)
        _ = (sumFinInt S - sumFinInt (fun i => S (P.perm (G.inv g) i))) -
            sumFinInt (fun _ => C g) := by rw [sumFinInt_sub, sumFinInt_sub]
        _ = -((n : Int) * C g) := by rw [sumFinInt_perm, Int.sub_self, sumFinInt_const]; omega
    rw [hsum_loc] at hsum_avg
    have hmul_eq : (n : Int) * ((N : Int) * dg) = (n : Int) * (-C g) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) (N : Int), Int.mul_assoc,
        Int.mul_neg, hsum_avg]
    have hcancel := int_mul_cancel_pos hn_pos hmul_eq
    exact ⟨dg, by omega⟩
  -- Define global coboundary m i = -(S i / N)
  let m : Fin n → Int := fun i => -(S i / (N : Int))
  refine ⟨m, fun g => ?_⟩
  rcases hCg g with ⟨dg, hdg⟩
  refine ⟨dg, fun i => ?_⟩
  have ha := havg g i
  rw [hdg] at ha
  have hdiff : S i - S (P.perm (G.inv g) i) = (N : Int) * (f g i - dg) := by
    rw [Int.mul_sub]
    omega
  -- Since N divides S i - S i', their remainders mod N are equal
  have hNpos : (0 : Int) < (N : Int) := by have := G.pos; omega
  have hmod : S i % (N : Int) = S (P.perm (G.inv g) i) % (N : Int) := by
    have h1 := Int.mul_ediv_add_emod (S i) (N : Int)
    have h2 := Int.mul_ediv_add_emod (S (P.perm (G.inv g) i)) (N : Int)
    have hr1 : 0 ≤ S i % (N : Int) ∧ S i % (N : Int) < (N : Int) :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hNpos⟩
    have hr2 : 0 ≤ S (P.perm (G.inv g) i) % (N : Int) ∧
        S (P.perm (G.inv g) i) % (N : Int) < (N : Int) :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hNpos⟩
    have hq : (N : Int) * (S i / (N : Int) - S (P.perm (G.inv g) i) / (N : Int) - (f g i - dg)) =
        S (P.perm (G.inv g) i) % (N : Int) - S i % (N : Int) := by
      rw [Int.mul_sub, Int.mul_sub]
      omega
    let q := S i / (N : Int) - S (P.perm (G.inv g) i) / (N : Int) - (f g i - dg)
    change (N : Int) * q = _ at hq
    have hq0 : q = 0 := by
      by_cases hqp : 1 ≤ q
      · have : (N : Int) * 1 ≤ (N : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega)
        omega
      · by_cases hqn : q ≤ -1
        · have : (N : Int) * q ≤ (N : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hqn (by omega)
          omega
        · omega
    rw [hq0, Int.mul_zero] at hq
    omega
  have h1 := Int.mul_ediv_add_emod (S i) (N : Int)
  have h2 := Int.mul_ediv_add_emod (S (P.perm (G.inv g) i)) (N : Int)
  have hmul : (N : Int) * (f g i) = (N : Int) * (permAct P g m i - m i + dg) := by
    simp only [permAct, m]
    rw [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_neg]
    omega
  exact int_mul_cancel_pos G.pos hmul

/-! ## Section 6: Part 4 — Explicit `PGL_4` Counterexample (`V_4` on `I_{V_4}`) -/

private def pgl4Cocycle (g i : Fin 4) : Int :=
  (if kleinV4.mul g i = ⟨0, by omega⟩ then 2 else 0) -
  (if i = ⟨0, by omega⟩ then 2 else 0)

private def pgl4LocalCoboundary (g i : Fin 4) : Int :=
  if g = ⟨0, by omega⟩ then 0
  else if i = ⟨0, by omega⟩ then 1
  else if i = g then -1
  else 0

private def pgl4DoubleCoboundary (i : Fin 4) : Int :=
  if i = ⟨0, by omega⟩ then 3 else -1

private theorem pgl4_counterexample :
    ∃ f : Fin 4 → Fin 4 → Int,
      (∀ g : Fin 4, InRootLattice4 (f g)) ∧
      (∀ g h i : Fin 4, f (kleinV4.mul g h) i = f g i + permAct kleinRegularAction g (f h) i) ∧
      (∀ g : Fin 4, ∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ i : Fin 4, f g i = permAct kleinRegularAction g m i - m i) ∧
      (¬ ∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ g i : Fin 4, f g i = permAct kleinRegularAction g m i - m i) ∧
      (∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ g i : Fin 4, 2 * f g i = permAct kleinRegularAction g m i - m i) := by
  refine ⟨pgl4Cocycle, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; unfold InRootLattice4; revert g; decide
  · decide
  · intro g
    refine ⟨pgl4LocalCoboundary g, ?_, ?_⟩
    · unfold InRootLattice4; revert g; decide
    · revert g; decide
  · rintro ⟨m, hroot, hm⟩
    have h1 := hm 1 0
    have h2 := hm 2 0
    have h3 := hm 3 0
    have hv1 : pgl4Cocycle 1 0 = -2 := by clear m hroot hm h1 h2 h3; decide
    have hv2 : pgl4Cocycle 2 0 = -2 := by clear m hroot hm h1 h2 h3; decide
    have hv3 : pgl4Cocycle 3 0 = -2 := by clear m hroot hm h1 h2 h3; decide
    have hp1 : permAct kleinRegularAction 1 m 0 = m 1 := rfl
    have hp2 : permAct kleinRegularAction 2 m 0 = m 2 := rfl
    have hp3 : permAct kleinRegularAction 3 m 0 = m 3 := rfl
    rw [hv1, hp1] at h1
    rw [hv2, hp2] at h2
    rw [hv3, hp3] at h3
    change m 0 + m 1 + m 2 + m 3 = 0 at hroot
    omega
  · refine ⟨pgl4DoubleCoboundary, ?_, by decide⟩
    unfold InRootLattice4; decide

/-! ## Section 7: Assembly of `OMA.S_mo_245670.main` -/

private theorem main_proved : type_of% @OMA.S_mo_245670.main := by
  refine ⟨?_, ?_, ?_, pgl4_counterexample⟩
  · intro N G eps f hcoc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hall g
      exact rank1_vanish_on_ker hcoc (hall g)
    · intro g hg
      exact rank1_vanish_on_ker hcoc hg
    · intro g h hg hh
      exact rank1_const_on_neg hcoc hg hh
    · intro hloc
      exact rank1_sha_zero hcoc hloc
  · intro N n G A f hcoc hloc
    exact signed_sha_zero A hcoc hloc
  · intro N n G P f hn hcoc hloc
    exact sl_sha_zero P hn hcoc hloc

end OMA.P_mo_245670

theorem OMA.solution : type_of% @OMA.S_mo_245670.main :=
  OMA.P_mo_245670.main_proved
