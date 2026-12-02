import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R1

/-
Erdős Problem 23, the n = 5 case: step `Erdos23.erdos_23.variants.n5.R2.H2.R2.H1.R1.H1`.

For `a t : Fin 5 → ℕ` with `∑ a = 22` and `t ≤ a` pointwise there is a cyclic index `i` with

  aᵢ aᵢ₊₁ + min (tᵢ+tᵢ₊₁+tᵢ₊₃) (tᵢ₊₂+tᵢ₊₄) ≤ 20 + tᵢ tᵢ₊₁ .

Write `u = t`, `s = a - u`.  For each `i` the two arguments of the `min` sum to `U = ∑ u`, so

  aᵢaᵢ₊₁ - uᵢuᵢ₊₁ + min (…) ≤ aᵢ aᵢ₊₁ + ⌊U/2⌋ .

If some adjacent product `aᵢ aᵢ₊₁` plus `⌊U/2⌋` is at most 20, that `i` works.  Otherwise all five
adjacent products are at least `21 - ⌊U/2⌋`, which forces `a` to be nearly uniform and `U` to be at
least 10; the remaining tuples are checked by kernel evaluation (`check_true`: a pruned enumeration
of the 131540 surviving `(a, u)` pairs, about 200000 visited nodes).

Every obligation below is discharged by the kernel; the only foundational principles are `propext`,
`Classical.choice` and `Quot.sound`.
-/

namespace E23Cut

/-- `dlor n lo f` is `f (lo+n) && f (lo+n-1) && … && f lo`. -/
def dlor (n lo : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f lo
  | k+1 => f (lo + k + 1) && dlor k lo f

def Fval (a0 a1 u0 u1 u2 u3 u4 : Nat) : Nat :=
  a0 * a1 - u0 * u1 + min (u0 + u1 + u3) (u2 + u4)

def chk (a0 a1 a2 a3 a4 u0 u1 u2 u3 u4 : Nat) : Bool :=
  if decide (Fval a0 a1 u0 u1 u2 u3 u4 ≤ 20) then true
  else if decide (Fval a1 a2 u1 u2 u3 u4 u0 ≤ 20) then true
  else if decide (Fval a2 a3 u2 u3 u4 u0 u1 ≤ 20) then true
  else if decide (Fval a3 a4 u3 u4 u0 u1 u2 ≤ 20) then true
  else decide (Fval a4 a0 u4 u0 u1 u2 u3 ≤ 20)

/-- `u₀ … u₄` is a composition of `b` with `uᵢ ≤ aᵢ`. -/
def ev4 (a0 a1 a2 a3 a4 u0 u1 u2 u3 : Nat) (b : Nat) : Bool :=
  if b ≤ a4 then chk a0 a1 a2 a3 a4 u0 u1 u2 u3 b else true

def ev3 (a0 a1 a2 a3 a4 u0 u1 u2 : Nat) (b : Nat) : Bool :=
  let hi := min a3 b
  let lo := if a4 < b then b - a4 else 0
  if lo ≤ hi then
    dlor (hi - lo) lo (fun u3 => ev4 a0 a1 a2 a3 a4 u0 u1 u2 u3 (b - u3))
  else true

def ev2 (a0 a1 a2 a3 a4 u0 u1 : Nat) (b : Nat) : Bool :=
  let hi := min a2 b
  let lo := if a3 + a4 < b then b - (a3 + a4) else 0
  if lo ≤ hi then
    dlor (hi - lo) lo (fun u2 => ev3 a0 a1 a2 a3 a4 u0 u1 u2 (b - u2))
  else true

def ev1 (a0 a1 a2 a3 a4 u0 : Nat) (b : Nat) : Bool :=
  let hi := min a1 b
  let lo := if a2 + a3 + a4 < b then b - (a2 + a3 + a4) else 0
  if lo ≤ hi then
    dlor (hi - lo) lo (fun u1 => ev2 a0 a1 a2 a3 a4 u0 u1 (b - u1))
  else true

def ev0 (a0 a1 a2 a3 a4 : Nat) (b : Nat) : Bool :=
  let hi := min a0 b
  let lo := if a1 + a2 + a3 + a4 < b then b - (a1 + a2 + a3 + a4) else 0
  if lo ≤ hi then
    dlor (hi - lo) lo (fun u0 => ev1 a0 a1 a2 a3 a4 u0 (b - u0))
  else true

def minP (a0 a1 a2 a3 a4 : Nat) : Nat :=
  min (min (min (min (a0*a1) (a1*a2)) (a2*a3)) (a3*a4)) (a4*a0)

def ulo (mp : Nat) : Nat := if 21 ≤ mp then 0 else 2*(21-mp)

def evU (a0 a1 a2 a3 a4 : Nat) (lo : Nat) : Nat → Bool
  | 0 => ev0 a0 a1 a2 a3 a4 lo
  | n+1 => evU a0 a1 a2 a3 a4 lo n && ev0 a0 a1 a2 a3 a4 (lo + n + 1)

def ea4 (a0 a1 a2 a3 : Nat) (b : Nat) : Bool :=
  if b ≤ 22 then
    let mp := minP a0 a1 a2 a3 b
    let lo := ulo mp
    if lo ≤ 22 then evU a0 a1 a2 a3 b lo (22 - lo) else true
  else true

def ea3 (a0 a1 a2 : Nat) (b : Nat) : Bool := dlor (min b 22) 0 (fun a3 => ea4 a0 a1 a2 a3 (b - a3))
def ea2 (a0 a1 : Nat) (b : Nat) : Bool := dlor (min b 22) 0 (fun a2 => ea3 a0 a1 a2 (b - a2))
def ea1 (a0 : Nat) (b : Nat) : Bool := dlor (min b 22) 0 (fun a1 => ea2 a0 a1 (b - a1))
def ea0 (b : Nat) : Bool := dlor (min b 22) 0 (fun a0 => ea1 a0 (b - a0))

def check : Bool := ea0 22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000000 in
theorem check_true : check = true := by decide




lemma dlor_spec {f : Nat → Bool} : ∀ (n lo : Nat), dlor n lo f = true → ∀ c : Nat,
    lo ≤ c → c ≤ lo + n → f c = true
  | 0, lo, h, c, hlo, hc => by
      have hce : c = lo := by omega
      subst hce
      simpa [dlor] using h
  | k+1, lo, h, c, hlo, hc => by
      have h' : f (lo + k + 1) = true ∧ dlor k lo f = true := by
        simpa [dlor, Bool.and_eq_true, Bool.and_eq_true] using h
      obtain ⟨h1, h2⟩ := h'
      rcases Nat.lt_or_ge c (lo + k + 1) with hlt | hge
      · exact dlor_spec k lo h2 c hlo (by omega)
      · have hce : c = lo + k + 1 := by omega
        subst hce
        exact h1

lemma ev4_spec {a0 a1 a2 a3 a4 u0 u1 u2 u3 b : Nat}
    (h : ev4 a0 a1 a2 a3 a4 u0 u1 u2 u3 b = true) (hb : b ≤ a4) :
    chk a0 a1 a2 a3 a4 u0 u1 u2 u3 b = true := by
  simpa [ev4, hb] using h

lemma ev3_spec {a0 a1 a2 a3 a4 u0 u1 u2 b u3 : Nat}
    (h : ev3 a0 a1 a2 a3 a4 u0 u1 u2 b = true)
    (hlo : (if a4 < b then b - a4 else 0) ≤ u3) (hhi : u3 ≤ min a3 b) :
    ev4 a0 a1 a2 a3 a4 u0 u1 u2 u3 (b - u3) = true := by
  have hle : (if a4 < b then b - a4 else 0) ≤ min a3 b := le_trans hlo hhi
  have h' : dlor (min a3 b - (if a4 < b then b - a4 else 0)) (if a4 < b then b - a4 else 0)
      (fun u3 => ev4 a0 a1 a2 a3 a4 u0 u1 u2 u3 (b - u3)) = true := by
    simpa [ev3, hle] using h
  exact dlor_spec _ _ h' u3 hlo (by omega)

lemma ev2_spec {a0 a1 a2 a3 a4 u0 u1 b u2 : Nat}
    (h : ev2 a0 a1 a2 a3 a4 u0 u1 b = true)
    (hlo : (if a3 + a4 < b then b - (a3 + a4) else 0) ≤ u2) (hhi : u2 ≤ min a2 b) :
    ev3 a0 a1 a2 a3 a4 u0 u1 u2 (b - u2) = true := by
  have hle : (if a3 + a4 < b then b - (a3 + a4) else 0) ≤ min a2 b := le_trans hlo hhi
  have h' : dlor (min a2 b - (if a3 + a4 < b then b - (a3 + a4) else 0))
      (if a3 + a4 < b then b - (a3 + a4) else 0)
      (fun u2 => ev3 a0 a1 a2 a3 a4 u0 u1 u2 (b - u2)) = true := by
    simpa [ev2, hle] using h
  exact dlor_spec _ _ h' u2 hlo (by omega)

lemma ev1_spec {a0 a1 a2 a3 a4 u0 b u1 : Nat}
    (h : ev1 a0 a1 a2 a3 a4 u0 b = true)
    (hlo : (if a2 + a3 + a4 < b then b - (a2 + a3 + a4) else 0) ≤ u1)
    (hhi : u1 ≤ min a1 b) :
    ev2 a0 a1 a2 a3 a4 u0 u1 (b - u1) = true := by
  have hle : (if a2 + a3 + a4 < b then b - (a2 + a3 + a4) else 0) ≤ min a1 b := le_trans hlo hhi
  have h' : dlor (min a1 b - (if a2 + a3 + a4 < b then b - (a2 + a3 + a4) else 0))
      (if a2 + a3 + a4 < b then b - (a2 + a3 + a4) else 0)
      (fun u1 => ev2 a0 a1 a2 a3 a4 u0 u1 (b - u1)) = true := by
    simpa [ev1, hle] using h
  exact dlor_spec _ _ h' u1 hlo (by omega)

lemma ev0_spec {a0 a1 a2 a3 a4 b u0 : Nat}
    (h : ev0 a0 a1 a2 a3 a4 b = true)
    (hlo : (if a1 + a2 + a3 + a4 < b then b - (a1 + a2 + a3 + a4) else 0) ≤ u0)
    (hhi : u0 ≤ min a0 b) :
    ev1 a0 a1 a2 a3 a4 u0 (b - u0) = true := by
  have hle : (if a1 + a2 + a3 + a4 < b then b - (a1 + a2 + a3 + a4) else 0) ≤ min a0 b :=
    le_trans hlo hhi
  have h' : dlor (min a0 b - (if a1 + a2 + a3 + a4 < b then b - (a1 + a2 + a3 + a4) else 0))
      (if a1 + a2 + a3 + a4 < b then b - (a1 + a2 + a3 + a4) else 0)
      (fun u0 => ev1 a0 a1 a2 a3 a4 u0 (b - u0)) = true := by
    simpa [ev0, hle] using h
  exact dlor_spec _ _ h' u0 hlo (by omega)

lemma evU_spec {a0 a1 a2 a3 a4 lo : Nat} :
    ∀ n : Nat, evU a0 a1 a2 a3 a4 lo n = true → ∀ U : Nat, lo ≤ U → U ≤ lo + n →
      ev0 a0 a1 a2 a3 a4 U = true
  | 0, h, U, hlo, hU => by
      have hUe : U = lo := by omega
      subst hUe
      simpa [evU] using h
  | n+1, h, U, hlo, hU => by
      have h' : evU a0 a1 a2 a3 a4 lo n = true ∧ ev0 a0 a1 a2 a3 a4 (lo + n + 1) = true := by
        simpa [evU, Bool.and_eq_true] using h
      obtain ⟨h1, h2⟩ := h'
      rcases Nat.lt_or_ge U (lo + n + 1) with hlt | hge
      · exact evU_spec n h1 U hlo (by omega)
      · have hUe : U = lo + n + 1 := by omega
        subst hUe
        exact h2

lemma ea4_spec {a0 a1 a2 a3 a4 : Nat} (h : ea4 a0 a1 a2 a3 a4 = true)
    (h4 : a4 ≤ 22) {U : Nat} (hU : U ≤ 22) (hlo : ulo (minP a0 a1 a2 a3 a4) ≤ U) :
    ev0 a0 a1 a2 a3 a4 U = true := by
  have hlo22 : ulo (minP a0 a1 a2 a3 a4) ≤ 22 := by omega
  have hh : evU a0 a1 a2 a3 a4 (ulo (minP a0 a1 a2 a3 a4))
      (22 - ulo (minP a0 a1 a2 a3 a4)) = true := by
    simpa [ea4, h4, hlo22] using h
  exact evU_spec (22 - ulo (minP a0 a1 a2 a3 a4)) hh U hlo (by omega)

lemma ea3_spec {a0 a1 a2 b a3 : Nat} (h : ea3 a0 a1 a2 b = true) (h3 : a3 ≤ min b 22) :
    ea4 a0 a1 a2 a3 (b - a3) = true := by
  have h' : dlor (min b 22) 0 (fun a3 => ea4 a0 a1 a2 a3 (b - a3)) = true := by
    simpa [ea3] using h
  exact dlor_spec _ 0 h' a3 (by omega) (by omega)

lemma ea2_spec {a0 a1 b a2 : Nat} (h : ea2 a0 a1 b = true) (h2 : a2 ≤ min b 22) :
    ea3 a0 a1 a2 (b - a2) = true := by
  have h' : dlor (min b 22) 0 (fun a2 => ea3 a0 a1 a2 (b - a2)) = true := by
    simpa [ea2] using h
  exact dlor_spec _ 0 h' a2 (by omega) (by omega)

lemma ea1_spec {a0 b a1 : Nat} (h : ea1 a0 b = true) (h1 : a1 ≤ min b 22) :
    ea2 a0 a1 (b - a1) = true := by
  have h' : dlor (min b 22) 0 (fun a1 => ea2 a0 a1 (b - a1)) = true := by
    simpa [ea1] using h
  exact dlor_spec _ 0 h' a1 (by omega) (by omega)

lemma chk_head {a0 a1 a2 a3 a4 u0 u1 u2 u3 u4 : Nat}
    (h : chk a0 a1 a2 a3 a4 u0 u1 u2 u3 u4 = true) :
    decide (Fval a0 a1 u0 u1 u2 u3 u4 ≤ 20) = true ∨
      decide (Fval a1 a2 u1 u2 u3 u4 u0 ≤ 20) = true ∨
      decide (Fval a2 a3 u2 u3 u4 u0 u1 ≤ 20) = true ∨
      decide (Fval a3 a4 u3 u4 u0 u1 u2 ≤ 20) = true ∨
      decide (Fval a4 a0 u4 u0 u1 u2 u3 ≤ 20) = true := by
  simp only [chk] at h
  split_ifs at h with h1 h2 h3 h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma min_half {x y U : Nat} (h : x + y = U) : min x y ≤ U / 2 := by
  have h2 : 2 * min x y ≤ U := by omega
  omega

lemma shift_le {A B T1 T2 M : Nat} (hp : T1 * T2 ≤ A * B) (h : A * B - T1 * T2 + M ≤ 20) :
    A * B + M ≤ 20 + T1 * T2 := by omega

lemma sum5 (f : Fin 5 → ℕ) : (∑ i : Fin 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : (∑ i : Fin 5, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
    simp [Fin.sum_univ_succ]
  rw [h]
  omega

/-- The five-class cut inequality. -/
theorem cut_ineq :
    ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 22 → t ≤ a →
      ∃ i, a i * a (i+1) + min (t i + t (i+1) + t (i+3)) (t (i+2) + t (i+4))
        ≤ 20 + t i * t (i+1) := by
  intro a t hsum hle
  have hle' : ∀ i : Fin 5, t i ≤ a i := fun i => hle i
  have ht0 : t 0 ≤ a 0 := hle' 0
  have ht1 : t 1 ≤ a 1 := hle' 1
  have ht2 : t 2 ≤ a 2 := hle' 2
  have ht3 : t 3 ≤ a 3 := hle' 3
  have ht4 : t 4 ≤ a 4 := hle' 4
  have hS : a 0 + a 1 + a 2 + a 3 + a 4 = 22 := by
    have h := hsum
    rw [sum5] at h
    exact h
  have hU22 : t 0 + t 1 + t 2 + t 3 + t 4 ≤ 22 := by
    have h : (∑ i : Fin 5, t i) ≤ (∑ i : Fin 5, a i) := Finset.sum_le_sum (fun i _ => hle' i)
    rw [hsum, sum5] at h
    exact h
  set U : Nat := t 0 + t 1 + t 2 + t 3 + t 4 with hUdef
  set mp : Nat := min (min (min (min (a 0 * a 1) (a 1 * a 2)) (a 2 * a 3)) (a 3 * a 4)) (a 4 * a 0)
    with hmpdef
  have hmp : mp = minP (a 0) (a 1) (a 2) (a 3) (a 4) := rfl
  by_cases hcase : 21 ≤ mp + U / 2
  · have hca0 : ea1 (a 0) (22 - a 0) = true := by
      have hh : dlor 22 0 (fun a0 => ea1 a0 (22 - a0)) = true := by
        simpa [check, ea0] using check_true
      have h := dlor_spec 22 0 hh (a 0) (by omega) (by omega)
      simpa using h
    have hca1 : ea2 (a 0) (a 1) (22 - a 0 - a 1) = true := by
      have hb : a 1 ≤ min (22 - a 0) 22 := by omega
      simpa using ea1_spec hca0 hb
    have hca2 : ea3 (a 0) (a 1) (a 2) (22 - a 0 - a 1 - a 2) = true := by
      have hb : a 2 ≤ min (22 - a 0 - a 1) 22 := by omega
      simpa using ea2_spec hca1 hb
    have hca3 : ea4 (a 0) (a 1) (a 2) (a 3) (22 - a 0 - a 1 - a 2 - a 3) = true := by
      have hb : a 3 ≤ min (22 - a 0 - a 1 - a 2) 22 := by omega
      simpa using ea3_spec hca2 hb
    have hA4 : a 4 = 22 - a 0 - a 1 - a 2 - a 3 := by omega
    have hlo : ulo (minP (a 0) (a 1) (a 2) (a 3) (22 - a 0 - a 1 - a 2 - a 3)) ≤ U := by
      have hmp' : minP (a 0) (a 1) (a 2) (a 3) (22 - a 0 - a 1 - a 2 - a 3)
          = minP (a 0) (a 1) (a 2) (a 3) (a 4) := by rw [hA4]
      rw [hmp', ← hmp]
      unfold ulo
      by_cases h21 : 21 ≤ mp
      · simp [h21]
      · simp only [h21, if_false]
        omega
    have hUev : ev0 (a 0) (a 1) (a 2) (a 3) (a 4) U = true := by
      have h4 : 22 - a 0 - a 1 - a 2 - a 3 ≤ 22 := by omega
      have h := ea4_spec hca3 h4 (U := U) (by omega) hlo
      rw [← hA4] at h
      exact h
    have hu0 : ev1 (a 0) (a 1) (a 2) (a 3) (a 4) (t 0) (U - t 0) = true := by
      have hhi : t 0 ≤ min (a 0) U := by omega
      have hlo0 : (if a 1 + a 2 + a 3 + a 4 < U then U - (a 1 + a 2 + a 3 + a 4) else 0) ≤ t 0 := by
        split_ifs with h1
        · omega
        · omega
      exact ev0_spec hUev hlo0 hhi
    have hu1 : ev2 (a 0) (a 1) (a 2) (a 3) (a 4) (t 0) (t 1) (U - t 0 - t 1) = true := by
      have hhi : t 1 ≤ min (a 1) (U - t 0) := by omega
      have hlo1 : (if a 2 + a 3 + a 4 < U - t 0 then U - t 0 - (a 2 + a 3 + a 4) else 0) ≤ t 1 := by
        split_ifs with h1
        · omega
        · omega
      exact ev1_spec hu0 hlo1 hhi
    have hu2 : ev3 (a 0) (a 1) (a 2) (a 3) (a 4) (t 0) (t 1) (t 2) (U - t 0 - t 1 - t 2) = true := by
      have hhi : t 2 ≤ min (a 2) (U - t 0 - t 1) := by omega
      have hlo2 : (if a 3 + a 4 < U - t 0 - t 1 then U - t 0 - t 1 - (a 3 + a 4) else 0) ≤ t 2 := by
        split_ifs with h1
        · omega
        · omega
      exact ev2_spec hu1 hlo2 hhi
    have hu3 : ev4 (a 0) (a 1) (a 2) (a 3) (a 4) (t 0) (t 1) (t 2) (t 3)
        (U - t 0 - t 1 - t 2 - t 3) = true := by
      have hhi : t 3 ≤ min (a 3) (U - t 0 - t 1 - t 2) := by omega
      have hlo3 : (if a 4 < U - t 0 - t 1 - t 2 then U - t 0 - t 1 - t 2 - a 4 else 0) ≤ t 3 := by
        split_ifs with h1
        · omega
        · omega
      exact ev3_spec hu2 hlo3 hhi
    have hchk : chk (a 0) (a 1) (a 2) (a 3) (a 4) (t 0) (t 1) (t 2) (t 3) (t 4) = true := by
      have hb : U - t 0 - t 1 - t 2 - t 3 ≤ a 4 := by omega
      have he : U - t 0 - t 1 - t 2 - t 3 = t 4 := by omega
      have h := ev4_spec hu3 hb
      rwa [he] at h
    rcases chk_head hchk with h | h | h | h | h
    · refine ⟨(0 : Fin 5), ?_⟩
      have h20 := of_decide_eq_true h
      have hp : t 0 * t 1 ≤ a 0 * a 1 := Nat.mul_le_mul (hle' 0) (hle' 1)
      have e1 : ((0 : Fin 5) + 1) = 1 := by decide
      have e2 : ((0 : Fin 5) + 2) = 2 := by decide
      have e3 : ((0 : Fin 5) + 3) = 3 := by decide
      have e4 : ((0 : Fin 5) + 4) = 4 := by decide
      show a 0 * a ((0:Fin 5)+1) + min (t 0 + t ((0:Fin 5)+1) + t ((0:Fin 5)+3))
        (t ((0:Fin 5)+2) + t ((0:Fin 5)+4)) ≤ 20 + t 0 * t ((0:Fin 5)+1)
      rw [e1, e2, e3, e4]
      exact shift_le hp h20
    · refine ⟨(1 : Fin 5), ?_⟩
      have h20 := of_decide_eq_true h
      have hp : t 1 * t 2 ≤ a 1 * a 2 := Nat.mul_le_mul (hle' 1) (hle' 2)
      have e1 : ((1 : Fin 5) + 1) = 2 := by decide
      have e2 : ((1 : Fin 5) + 2) = 3 := by decide
      have e3 : ((1 : Fin 5) + 3) = 4 := by decide
      have e4 : ((1 : Fin 5) + 4) = 0 := by decide
      show a 1 * a ((1:Fin 5)+1) + min (t 1 + t ((1:Fin 5)+1) + t ((1:Fin 5)+3))
        (t ((1:Fin 5)+2) + t ((1:Fin 5)+4)) ≤ 20 + t 1 * t ((1:Fin 5)+1)
      rw [e1, e2, e3, e4]
      exact shift_le hp h20
    · refine ⟨(2 : Fin 5), ?_⟩
      have h20 := of_decide_eq_true h
      have hp : t 2 * t 3 ≤ a 2 * a 3 := Nat.mul_le_mul (hle' 2) (hle' 3)
      have e1 : ((2 : Fin 5) + 1) = 3 := by decide
      have e2 : ((2 : Fin 5) + 2) = 4 := by decide
      have e3 : ((2 : Fin 5) + 3) = 0 := by decide
      have e4 : ((2 : Fin 5) + 4) = 1 := by decide
      show a 2 * a ((2:Fin 5)+1) + min (t 2 + t ((2:Fin 5)+1) + t ((2:Fin 5)+3))
        (t ((2:Fin 5)+2) + t ((2:Fin 5)+4)) ≤ 20 + t 2 * t ((2:Fin 5)+1)
      rw [e1, e2, e3, e4]
      exact shift_le hp h20
    · refine ⟨(3 : Fin 5), ?_⟩
      have h20 := of_decide_eq_true h
      have hp : t 3 * t 4 ≤ a 3 * a 4 := Nat.mul_le_mul (hle' 3) (hle' 4)
      have e1 : ((3 : Fin 5) + 1) = 4 := by decide
      have e2 : ((3 : Fin 5) + 2) = 0 := by decide
      have e3 : ((3 : Fin 5) + 3) = 1 := by decide
      have e4 : ((3 : Fin 5) + 4) = 2 := by decide
      show a 3 * a ((3:Fin 5)+1) + min (t 3 + t ((3:Fin 5)+1) + t ((3:Fin 5)+3))
        (t ((3:Fin 5)+2) + t ((3:Fin 5)+4)) ≤ 20 + t 3 * t ((3:Fin 5)+1)
      rw [e1, e2, e3, e4]
      exact shift_le hp h20
    · refine ⟨(4 : Fin 5), ?_⟩
      have h20 := of_decide_eq_true h
      have hp : t 4 * t 0 ≤ a 4 * a 0 := Nat.mul_le_mul (hle' 4) (hle' 0)
      have e1 : ((4 : Fin 5) + 1) = 0 := by decide
      have e2 : ((4 : Fin 5) + 2) = 1 := by decide
      have e3 : ((4 : Fin 5) + 3) = 2 := by decide
      have e4 : ((4 : Fin 5) + 4) = 3 := by decide
      show a 4 * a ((4:Fin 5)+1) + min (t 4 + t ((4:Fin 5)+1) + t ((4:Fin 5)+3))
        (t ((4:Fin 5)+2) + t ((4:Fin 5)+4)) ≤ 20 + t 4 * t ((4:Fin 5)+1)
      rw [e1, e2, e3, e4]
      exact shift_le hp h20
  · have hA : mp + U / 2 ≤ 20 := by omega
    rcases Nat.lt_or_ge (a 0 * a 1 + U / 2) 21 with h5 | h5
    · refine ⟨(0 : Fin 5), ?_⟩
      have hb : a 0 * a 1 + U / 2 ≤ 20 := by omega
      have hm : min (t 0 + t 1 + t 3) (t 2 + t 4) ≤ U / 2 := by
        apply min_half (U := U); omega
      have e1 : ((0 : Fin 5) + 1) = 1 := by decide
      have e2 : ((0 : Fin 5) + 2) = 2 := by decide
      have e3 : ((0 : Fin 5) + 3) = 3 := by decide
      have e4 : ((0 : Fin 5) + 4) = 4 := by decide
      show a 0 * a ((0:Fin 5)+1) + min (t 0 + t ((0:Fin 5)+1) + t ((0:Fin 5)+3))
        (t ((0:Fin 5)+2) + t ((0:Fin 5)+4)) ≤ 20 + t 0 * t ((0:Fin 5)+1)
      rw [e1, e2, e3, e4]
      omega
    rcases Nat.lt_or_ge (a 1 * a 2 + U / 2) 21 with h5 | h5
    · refine ⟨(1 : Fin 5), ?_⟩
      have hb : a 1 * a 2 + U / 2 ≤ 20 := by omega
      have hm : min (t 1 + t 2 + t 4) (t 3 + t 0) ≤ U / 2 := by
        apply min_half (U := U); omega
      have e1 : ((1 : Fin 5) + 1) = 2 := by decide
      have e2 : ((1 : Fin 5) + 2) = 3 := by decide
      have e3 : ((1 : Fin 5) + 3) = 4 := by decide
      have e4 : ((1 : Fin 5) + 4) = 0 := by decide
      show a 1 * a ((1:Fin 5)+1) + min (t 1 + t ((1:Fin 5)+1) + t ((1:Fin 5)+3))
        (t ((1:Fin 5)+2) + t ((1:Fin 5)+4)) ≤ 20 + t 1 * t ((1:Fin 5)+1)
      rw [e1, e2, e3, e4]
      omega
    rcases Nat.lt_or_ge (a 2 * a 3 + U / 2) 21 with h5 | h5
    · refine ⟨(2 : Fin 5), ?_⟩
      have hb : a 2 * a 3 + U / 2 ≤ 20 := by omega
      have hm : min (t 2 + t 3 + t 0) (t 4 + t 1) ≤ U / 2 := by
        apply min_half (U := U); omega
      have e1 : ((2 : Fin 5) + 1) = 3 := by decide
      have e2 : ((2 : Fin 5) + 2) = 4 := by decide
      have e3 : ((2 : Fin 5) + 3) = 0 := by decide
      have e4 : ((2 : Fin 5) + 4) = 1 := by decide
      show a 2 * a ((2:Fin 5)+1) + min (t 2 + t ((2:Fin 5)+1) + t ((2:Fin 5)+3))
        (t ((2:Fin 5)+2) + t ((2:Fin 5)+4)) ≤ 20 + t 2 * t ((2:Fin 5)+1)
      rw [e1, e2, e3, e4]
      omega
    rcases Nat.lt_or_ge (a 3 * a 4 + U / 2) 21 with h5 | h5
    · refine ⟨(3 : Fin 5), ?_⟩
      have hb : a 3 * a 4 + U / 2 ≤ 20 := by omega
      have hm : min (t 3 + t 4 + t 1) (t 0 + t 2) ≤ U / 2 := by
        apply min_half (U := U); omega
      have e1 : ((3 : Fin 5) + 1) = 4 := by decide
      have e2 : ((3 : Fin 5) + 2) = 0 := by decide
      have e3 : ((3 : Fin 5) + 3) = 1 := by decide
      have e4 : ((3 : Fin 5) + 4) = 2 := by decide
      show a 3 * a ((3:Fin 5)+1) + min (t 3 + t ((3:Fin 5)+1) + t ((3:Fin 5)+3))
        (t ((3:Fin 5)+2) + t ((3:Fin 5)+4)) ≤ 20 + t 3 * t ((3:Fin 5)+1)
      rw [e1, e2, e3, e4]
      omega
    · refine ⟨(4 : Fin 5), ?_⟩
      have hb : a 4 * a 0 + U / 2 ≤ 20 := by
        have hm4 : mp ≤ a 4 * a 0 := by rw [hmpdef]; omega
        omega
      have hm : min (t 4 + t 0 + t 2) (t 1 + t 3) ≤ U / 2 := by
        apply min_half (U := U); omega
      have e1 : ((4 : Fin 5) + 1) = 0 := by decide
      have e2 : ((4 : Fin 5) + 2) = 1 := by decide
      have e3 : ((4 : Fin 5) + 3) = 2 := by decide
      have e4 : ((4 : Fin 5) + 4) = 3 := by decide
      show a 4 * a ((4:Fin 5)+1) + min (t 4 + t ((4:Fin 5)+1) + t ((4:Fin 5)+3))
        (t ((4:Fin 5)+2) + t ((4:Fin 5)+4)) ≤ 20 + t 4 * t ((4:Fin 5)+1)
      rw [e1, e2, e3, e4]
      omega


end E23Cut

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R1.H1 := by
  intro a t hsum hle
  exact E23Cut.cut_ineq a t hsum hle
