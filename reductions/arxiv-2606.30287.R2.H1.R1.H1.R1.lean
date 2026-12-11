import OMAReductions.R_arxiv_2606_30287_R2_H1_R1

/-!
# A simultaneous four-bin test for two critical weights

Consider the no-heavier-exterior step of #170243, with critical weights
A ≥ B and p = A+B. Color the exterior coordinates independently and uniformly
with four colors. For a bin of load z, integrate the two critical coordinates
at bias 1/4. Sixteen times its conditional probability of success takes
values 0, 1, 4, 7, 16 as z crosses the strict thresholds 0, B, A, p.

If every coloring has total score at least 16, averaging the four bins gives
success probability at least 1/4. The merged increasing-event inequality then
gives the result at bias p, with the event fixed. A coloring with score below
16 fits one of four maximal capacity profiles. The remaining steps impose
these profiles on the original exterior coordinates and retain every
hypothesis of the merged step. In particular, their capacity sums rule out
any counterexample when 2p−1/2 < B < 1−3p, for any number of coordinates.
-/

noncomputable section

open Finset

namespace OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![w b,w a,w a,w a] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![w b,w b,w a,s] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H3 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![0,w a,w a,s] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H4 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![0,w b,s,s] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

/-- A uniform four-colouring gives the product Bernoulli(1/4) law in each bin. -/
theorem four_colour_average {m : ℕ} (g : (Fin m → Bool) → ℝ)
    (h : ∀ y : Fin m → Fin 4,
      16 ≤ ∑ c : Fin 4, g (fun i => decide (y i = c))) :
    4 ≤ ∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x := by
  classical
  let d := fun _ : Fin 4 => (1/4:ℝ)
  have total : (∑ y : Fin m → Fin 4, ∏ i, d (y i)) = 1 := by
    rw [← Fintype.prod_sum]
    norm_num [d]
  have balance (c : Fin 4) : ∀ b : Bool,
      (∑ j : Fin 4, if decide (j = c) = b then d j else 0) =
        if b then (1/4:ℝ) else 1-1/4 := by
    apply OMA.R_arxiv_2606_30287_R2.balanced_of_true
    · norm_num [d]
    · simp [d]
  have marginal (c : Fin 4) :
      (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x) =
      ∑ y : Fin m → Fin 4, (∏ i, d (y i)) * g (fun i => decide (y i = c)) := by
    simpa only [balance c, Function.comp_def] using
      OMA.R_arxiv_2606_30287_R2.product_pushforward (I := Fin m)
        (fun j : Fin 4 => decide (j=c)) d g
  have dnonneg (y : Fin m → Fin 4) : 0 ≤ ∏ i, d (y i) :=
    Finset.prod_nonneg fun i _ => by norm_num [d]
  have bound := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (h y)
      (dnonneg y)
  simp_rw [Finset.mul_sum] at bound
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at bound
  simp_rw [← marginal] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at bound
  linarith only [bound]

/-- A deterministic bound for the four outside bins gives the exact strict-event bound
at every bias from one quarter up to one. -/
theorem quarter_pair_bound (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (hp : 1/4 ≤ p) (hp' : p < 1)
    (hscore : ∀ y : Fin m → Fin 4,
      16 ≤ ∑ c : Fin 4, (let z := ∑ i ∈ Sᶜ, if y i = c then w i else 0
        (if 0 < z then (1:ℝ) else 0) + 3*(if w a < z then (1:ℝ) else 0) +
          3*(if w b < z then (1:ℝ) else 0) + 9*(if w a+w b < z then (1:ℝ) else 0))) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  let z (x : Fin m → Bool) := ∑ i ∈ Sᶜ, if x i then w i else 0
  let t (u : ℝ) (x : Fin m → Bool) := if u < z x then (1:ℝ) else 0
  let g (x : Fin m → Bool) := t 0 x + 3 * t (w a) x + 3 * t (w b) x + 9 * t (w a+w b) x
  have score := four_colour_average g (by simpa only [g,t,z,decide_eq_true_eq] using hscore)
  let q := (1/4:ℝ)
  let B (x : Fin m → Bool) := ∏ i, if x i then q else 1-q
  have score' : 4 ≤ (∑ x, B x * t 0 x) + 3*(∑ x, B x * t (w a) x) +
      3*(∑ x, B x * t (w b) x) + 9*(∑ x, B x * t (w a+w b) x) := by
    change 4 ≤ ∑ x, B x * (t 0 x + 3*t (w a) x + 3*t (w b) x + 9*t (w a+w b) x) at score
    simpa only [mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum] using score
  have sab : ∑ i ∈ S, w i = w a + w b := by rw [hS]; simp [hab]
  let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) < z x)
  have base : q ≤ ∑ x : Fin m → Bool, B x * (if f x then (1:ℝ) else 0) := by
    simp only [f,decide_eq_true_eq,z,B]
    rw [OMA.R_arxiv_2606_30287_R2_H1_R1.pair_split m w q S a b hab hS, sab]
    change q ≤ q^2*(∑ x, B x * t 0 x) + q*(1-q)*((∑ x, B x*t (w a) x) +
      (∑ x, B x*t (w b) x)) + (1-q)^2*(∑ x, B x*t (w a+w b) x)
    dsimp only [q]
    linarith only [score']
  have mono : Monotone f := by
    intro x y hxy
    have hle (i : Fin m) : (if x i then w i else 0) ≤ (if y i then w i else 0) := by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) hi)
    have hanti (i : Fin m) : (if y i then 0 else w i) ≤ (if x i then 0 else w i) := by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) hi)
    by_cases won : (∑ i ∈ S, if x i then 0 else w i) < z x
    · have hy := lt_of_le_of_lt (Finset.sum_le_sum (s := S) (fun i _ => hanti i)) won
      have hz : z x ≤ z y := Finset.sum_le_sum (fun i _ => hle i)
      simp [f,won,hy.trans_le hz]
    · simp [f,won]
  simpa only [f,z,decide_eq_true_eq] using
    OMA.R_arxiv_2606_30287_R2.increasing_event_bound (p := q) (by norm_num [q]) hp hp' f mono base

/-- The score jumps only at the four strict thresholds. An upper bound on the
level of a bin therefore gives a closed upper bound on its load. -/
theorem score_levels (a b : ℝ) (y : Fin 4 → ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (bad : (∑ c, ((if 0 < y c then (1:ℝ) else 0) + 3*(if a < y c then (1:ℝ) else 0) +
      3*(if b < y c then (1:ℝ) else 0) + 9*(if a+b < y c then (1:ℝ) else 0))) < 16) :
    ∃ s : Fin 4 → Fin 5, (∑ j, (![0,1,4,7,16] (s j) : ℕ)) < 16 ∧
      ∀ (j : Fin 4) (k : Fin 5), k < 4 → s j ≤ k → y j ≤ ![0,b,a,a+b,a+b] k := by
  classical
  let s (j : Fin 4) : Fin 5 :=
    if a+b < y j then 4 else if a < y j then 3 else if b < y j then 2 else if 0 < y j then 1 else 0
  have hab : a ≤ a+b := by linarith
  have scores (j : Fin 4) : ((![0,1,4,7,16] (s j) : ℕ) : ℝ) =
      (if 0 < y j then (1:ℝ) else 0) + 3*(if a < y j then (1:ℝ) else 0) +
      3*(if b < y j then (1:ℝ) else 0) + 9*(if a+b < y j then (1:ℝ) else 0) := by
    have table : ∀ k : Fin 5, ((![0,1,4,7,16] k : ℕ) : ℝ) = (![0,1,4,7,16] k : ℝ) := by
      intro k
      fin_cases k <;> first | rfl | exact Nat.cast_zero | exact Nat.cast_one
    have h0 : (![0,1,4,7,16] (0:Fin 5) : ℝ) = 0 := rfl
    have h1 : (![0,1,4,7,16] (1:Fin 5) : ℝ) = 1 := rfl
    have h2 : (![0,1,4,7,16] (2:Fin 5) : ℝ) = 4 := rfl
    have h3 : (![0,1,4,7,16] (3:Fin 5) : ℝ) = 7 := rfl
    have h4 : (![0,1,4,7,16] (4:Fin 5) : ℝ) = 16 := rfl
    rw [table]
    dsimp only [s]
    split_ifs <;> simp only [h0,h1,h2,h3,h4] <;> linarith
  refine ⟨s, ?_, ?_⟩
  · simp_rw [← scores] at bad
    exact_mod_cast bad
  · intro j k hk hl
    dsimp only [s] at hl
    fin_cases k
    · change y j ≤ 0
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · change y j ≤ b
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · change y j ≤ a
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · change y j ≤ a+b
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · exact False.elim ((by decide : ¬ (4 : Fin 5) < 4) hk)

/-- A permutation of the four bins converts an ordered list of capacity bounds
into a coloring with the corresponding capacity at each prescribed label. -/
theorem recolor_four_bins {m : ℕ} {w : Fin m → ℝ} {S : Finset (Fin m)}
    {y : Fin m → Fin 4} {cap : Fin 4 → ℝ} (e : Equiv.Perm (Fin 4))
    (h : ∀ j, (∑ i ∈ Sᶜ, if y i = j then w i else 0) ≤ cap (e j)) :
    ∀ c, (∑ i ∈ Sᶜ, if e (y i) = c then w i else 0) ≤ cap c := by
  intro c
  have h' := h (e.symm c)
  simpa only [Equiv.apply_symm_apply, e.eq_symm_apply] using h'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sortedTable : ∀ i j k l : Fin 5, i≤j → j≤k → k≤l →
    (![0,1,4,7,16] : Fin 5 → ℕ) i + (![0,1,4,7,16] : Fin 5 → ℕ) j + (![0,1,4,7,16] : Fin 5 → ℕ) k + (![0,1,4,7,16] : Fin 5 → ℕ) l < 16 →
    (i≤1 ∧ j≤2 ∧ k≤2 ∧ l≤2) ∨ (i≤1 ∧ j≤1 ∧ k≤2 ∧ l≤3) ∨
    (i≤0 ∧ j≤2 ∧ k≤2 ∧ l≤3) ∨ (i≤0 ∧ j≤1 ∧ k≤3 ∧ l≤3) := by decide

/-- Four ordered capacities cover every subcritical score, up to relabeling colors. -/
theorem capacity_classes (s : Fin 4 → Fin 5) (hs : ∑ j, (![0,1,4,7,16] : Fin 5 → ℕ) (s j) < 16) :
    ∃ e : Equiv.Perm (Fin 4), (∀ j, s j ≤ (![1,2,2,2] : Fin 4 → Fin 5) (e j)) ∨ (∀ j, s j ≤ (![1,1,2,3] : Fin 4 → Fin 5) (e j)) ∨
      (∀ j, s j ≤ (![0,2,2,3] : Fin 4 → Fin 5) (e j)) ∨ (∀ j, s j ≤ (![0,1,3,3] : Fin 4 → Fin 5) (e j)) := by
  let e := Tuple.sort s
  let v := s ∘ e
  have hm : Monotone v := Tuple.monotone_sort s
  have he : (∑ j, (![0,1,4,7,16] : Fin 5 → ℕ) (v j)) = ∑ j, (![0,1,4,7,16] : Fin 5 → ℕ) (s j) := Equiv.sum_comp e (fun k => (![0,1,4,7,16] : Fin 5 → ℕ) (s k))
  have hh := he.trans_lt hs
  rw [Fin.sum_univ_four] at hh
  have hc := sortedTable (v 0) (v 1) (v 2) (v 3) (hm (by decide : (0:Fin 4)≤1))
    (hm (by decide : (1:Fin 4)≤2)) (hm (by decide : (2:Fin 4)≤3)) hh
  have transfer (c : Fin 4 → Fin 5) (h : ∀ j, v j ≤ c j) (j : Fin 4) : s j ≤ c (e.symm j) := by
    simpa [v] using h (e.symm j)
  refine ⟨e.symm, ?_⟩
  rcases hc with h | h | h | h
  · left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; right; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- Four loads whose total exceeds both possible losing capacities have
at least one full unit of conditional winning probability in aggregate. -/
theorem four_bin_score (a b : ℝ) (y : Fin 4 → ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (h₁ : 3*a+b < ∑ i, y i) (h₂ : 2*a+3*b < ∑ i, y i) :
    16 ≤ ∑ i, ((if 0 < y i then (1:ℝ) else 0) +
      3*(if a < y i then (1:ℝ) else 0) + 3*(if b < y i then (1:ℝ) else 0) +
      9*(if a+b < y i then (1:ℝ) else 0)) := by
  classical
  let hit (t : ℝ) (i : Fin 4) : ℕ := if t < y i then 1 else 0
  let count (t : ℝ) := ∑ i, hit t i
  have cast_hit (t : ℝ) (i : Fin 4) :
      (if t < y i then (1 : ℝ) else 0) = (hit t i : ℝ) := by
    by_cases h : t < y i <;> simp [hit, h]
  have count_cast (t : ℝ) : ∑ i, (hit t i : ℝ) = (count t : ℝ) := by
    simp [count]
  simp_rw [cast_hit, Finset.sum_add_distrib, ← Finset.mul_sum, count_cast]
  suffices H : 16 ≤ count 0 + 3 * count a + 3 * count b + 9 * count (a+b) by
    exact_mod_cast H
  by_contra! bad
  have anti {s t : ℝ} (h : s ≤ t) : count t ≤ count s := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [hit]
    split_ifs <;> (first | omega | linarith)
  have hA := anti hba
  have hB := anti hb
  have hP := anti (show a ≤ a+b by linarith)
  have h4 : count 0 ≤ 4 := by
    calc count 0 ≤ ∑ _i : Fin 4, 1 := by
          apply Finset.sum_le_sum
          intro i _
          dsimp [hit]
          split_ifs <;> omega
         _ = 4 := by simp
  have no_win : count (a+b) = 0 := by omega
  have bounded (i : Fin 4) : y i ≤ a+b := by
    by_contra! hi
    have one : hit (a+b) i = 1 := by simp [hit, hi]
    have le : hit (a+b) i ≤ count (a+b) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (hit (a+b) j)) (Finset.mem_univ i)
    omega
  have key : ∑ i, y i ≤ (a-b) * (count b : ℝ) + b * ((count 0 : ℝ) + (count a : ℝ)) := by
    calc ∑ i, y i ≤ ∑ i, ((a-b) * (hit b i : ℝ) + b * ((hit 0 i : ℝ) + (hit a i : ℝ))) := by
          apply Finset.sum_le_sum
          intro i _
          have := bounded i
          simp only [← cast_hit]
          split_ifs <;> linarith
         _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count_cast]
  have alternatives : (count b ≤ 2 ∧ count 0 + count a ≤ 5) ∨
      (count b ≤ 3 ∧ count 0 + count a ≤ 4) := by omega
  rcases alternatives with ⟨h,k⟩ | ⟨h,k⟩
  · have h' : (count b : ℝ) ≤ 2 := by exact_mod_cast h
    have k' : (count 0 : ℝ) + (count a : ℝ) ≤ 5 := by exact_mod_cast k
    linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left k' hb]
  · have h' : (count b : ℝ) ≤ 3 := by exact_mod_cast h
    have k' : (count 0 : ℝ) + (count a : ℝ) ≤ 4 := by exact_mod_cast k
    linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left k' hb]

/-- The total exterior mass rules out all four deficient profiles in this open region. -/
theorem two_weight_region {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hw : ∀ i, 0 ≤ w i) (hba : w b ≤ w a)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a + w b)
    (hp : 1/4 ≤ p) (hp' : p < 1) (lower : 2*p-1/2 < w b) (upper : w b < 1-3*p) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  apply quarter_pair_bound m w S a b hab hS hw p hp hp'
  intro y
  let z (c : Fin 4) := ∑ i ∈ Sᶜ, if y i = c then w i else 0
  have hload : ∑ c, z c = 1-p := by
    have hsum : (∑ i ∈ S, w i) + ∑ i ∈ Sᶜ, w i = 1 :=
      (Finset.sum_add_sum_compl S w).trans htotal
    have hpS : ∑ i ∈ S, w i = p := by simp [hS, hab, hs]
    rw [hpS] at hsum
    calc
      ∑ c, z c = ∑ i ∈ Sᶜ, w i := by
        dsimp [z]
        rw [Finset.sum_comm]
        simp
      _ = 1-p := by linarith
  exact four_bin_score (w a) (w b) z (hw b) hba (by linarith) (by linarith)


theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2606_30287_R2_H1_R1.H1 := by
  classical
  intro h₁ h₂ h₃ h₄ m w S a b hab hS hba hm hw htotal p hp hp'
     hfar hsmall hspread hpartner hpack hmax hpeel hunits
  have sab : p = w a + w b := by simp [p,hS,hab]
  let load (y : Fin m → Fin 4) (j : Fin 4) := ∑ i ∈ Sᶜ, if y i = j then w i else 0
  let score (u : ℝ) := (if 0 < u then (1:ℝ) else 0) +
    3*(if w a < u then (1:ℝ) else 0) + 3*(if w b < u then (1:ℝ) else 0) +
    9*(if w a+w b < u then (1:ℝ) else 0)
  by_cases good : ∀ y : Fin m → Fin 4, 16 ≤ ∑ j, score (load y j)
  · exact quarter_pair_bound m w S a b hab hS (fun i => (hw i).le) p hp.le
        (lt_trans hp' (by norm_num)) good
  push Not at good
  obtain ⟨y, bad⟩ := good
  obtain ⟨s, hs, bound⟩ := score_levels (w a) (w b) (load y) (hw b).le hba bad
  let cap : Fin 5 → ℝ := ![0, w b, w a, w a+w b, w a+w b]
  have fit (K : Fin 4 → Fin 5) (V : Fin 4 → ℝ) (ceiling : ∀ j, K j < 4)
      (value : ∀ j, cap (K j) = V j)
      (perm : ∃ e : Equiv.Perm (Fin 4), ∀ j, s j ≤ K (e j)) :
      ∃ z : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if z i = c then w i else 0) ≤ V c := by
    obtain ⟨e, he⟩ := perm
    refine ⟨fun i => e (y i), recolor_four_bins e ?_⟩
    intro j
    rw [← value]
    exact bound j (K (e j)) (ceiling _) (he j)
  obtain ⟨e, h | h | h | h⟩ := capacity_classes s hs
  · apply h₁ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![1,2,2,2] ![w b,w a,w a,w a] (by decide) (by intro j; fin_cases j <;> rfl) ⟨e, h⟩
  · apply h₂ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![1,1,2,3] ![w b,w b,w a,p] (by decide) (by intro j; fin_cases j <;> first | rfl | exact sab.symm) ⟨e, h⟩
  · apply h₃ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![0,2,2,3] ![0,w a,w a,p] (by decide) (by intro j; fin_cases j <;> first | rfl | exact sab.symm) ⟨e, h⟩
  · apply h₄ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![0,1,3,3] ![0,w b,p,p] (by decide) (by intro j; fin_cases j <;> first | rfl | exact sab.symm) ⟨e, h⟩


end OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R1
