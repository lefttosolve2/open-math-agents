import OMAReductions.R_arxiv_2606_30287_R2_H1_R1

/-!
# A revealed heavy exterior weight in the two-critical Bernoulli step

Let the critical weights be A ≥ B, with p = A+B. Expose a heaviest
coordinate C > A together with the two critical coordinates, and put D = p−C.
At bias 1/4, conditional on the remaining selected load z, the exact success
probability is (7+3g(z))/64. The six values of g are 0,1,4,7,10,19 at the
successive strict thresholds 0,D,B,A,p.

Color the remaining coordinates independently and uniformly in four colors.
A total score of at least 12 in every coloring proves the desired probability
bound, by averaging at 1/4 and applying the merged increasing-event theorem.
A deficient coloring fits one of four capacity vectors. Total mass excludes
two, leaving (D,D,D,A) and (D,D,B,B). In either case p > 2/7 and B > 1−3p.
The theorem heavy_through_two_sevenths proves the whole lower range without
using the merged partner, unit-count, or four-bin packing assumptions.
-/

noncomputable section

open Finset

namespace OMA.R_arxiv_2606_30287_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      2/7 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      c ∉ S → w a < w c → (∀ i, w i ≤ w c) →
      (1-s) * (2-s) < (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
          2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
        s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) →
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
      1-3*s < w b → 2*w c ≤ 5*s-1-w b →
      (∃ z : Fin m → Fin 4, ∀ j, (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤
        ![s-w c,s-w c,s-w c,w a] j) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      2/7 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      c ∉ S → w a < w c → (∀ i, w i ≤ w c) →
      (1-s) * (2-s) < (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
          2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
        s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) →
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
      1-3*s < w b → w c ≤ 3*s-1+2*w b →
      (∃ z : Fin m → Fin 4, ∀ j, (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤
        ![s-w c,s-w c,w b,w b] j) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

open Finset OMA.R_arxiv_2606_30287_R2_H1_R1

/-- Exact score at bias one quarter after revealing the marked pair and a
heavier exterior coordinate. All thresholds use strict exceedance. -/
theorem triple_quarter (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hc : c ∉ S) (hw : ∀ i, 0 ≤ w i)
    (hba : w b ≤ w a) (hca : w a < w c) :
    64 * (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
      (if (∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) =
      7 + 3 * ∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
        (let z := ∑ i ∈ Sᶜ.erase c, if x i then w i else 0;
          (if 0 < z then (1:ℝ) else 0) +
          3 * ((if w a+w b-w c < z then (1:ℝ) else 0) + (if w b < z then (1:ℝ) else 0) +
            (if w a < z then (1:ℝ) else 0)) + 9 * (if w a+w b < z then (1:ℝ) else 0)) := by
  classical
  let outsideLoad (n : ℕ) (v : Fin n → ℝ) (A : Finset (Fin n)) (k : Fin n) (y : Fin n → Bool) : ℝ :=
    ∑ i ∈ Aᶜ.erase k, if y i then v i else 0
  let selectorScore (u v h z : ℝ) : ℝ :=
    (if 0 < z then (1:ℝ) else 0) +
    3 * ((if u+v-h < z then (1:ℝ) else 0) + (if v < z then (1:ℝ) else 0) +
      (if u < z then (1:ℝ) else 0)) + 9 * (if u+v < z then (1:ℝ) else 0)
  let s : ℝ := 1/4
  let B (x : Fin m → Bool) := ∏ i, if x i then s else 1-s
  let I (u : ℝ) (x : Fin m → Bool) := if u < outsideLoad m w S c x then (1:ℝ) else 0
  let T (u : ℝ) := ∑ x : Fin m → Bool, B x * I u x
  let U (u : ℝ) := ∑ x : Fin m → Bool, B x *
    (if u < ∑ i ∈ Sᶜ, if x i then w i else 0 then (1:ℝ) else 0)
  have inv (u : ℝ) (x : Fin m → Bool) (v : Bool) :
      I u (Function.update x c v) = I u x := by
    have same : outsideLoad m w S c (Function.update x c v) = outsideLoad m w S c x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [I, same]
  have split_tail (u : ℝ) : U u = (1-s)*T u + s*T (u-w c) := by
    have neg := (integrate_coord s c (I u) (inv u)).2
    have pos := (integrate_coord s c (I (u-w c)) (inv (u-w c))).1
    change (∑ x, B x * ((if x c then 0 else 1) * I u x)) = (1-s)*T u at neg
    change (∑ x, B x * ((if x c then 1 else 0) * I (u-w c) x)) = s*T (u-w c) at pos
    rw [← neg, ← pos, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have whole : (∑ i ∈ Sᶜ, if x i then w i else 0) =
        (if x c then w c else 0) + outsideLoad m w S c x :=
      (Finset.add_sum_erase Sᶜ _ (Finset.mem_compl.mpr hc)).symm
    rw [whole]
    have shifted : u < w c + outsideLoad m w S c x ↔ u-w c < outsideLoad m w S c x := by
      constructor <;> intro h <;> linarith
    cases x c <;> simp [I, shifted]
  have normalized : ∑ x : Fin m → Bool, B x = 1 := by
    change (∑ x : Fin m → Bool, ∏ i, if x i then s else 1-s) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Bool) => if v then s else 1-s)]
    simp
  have below (u : ℝ) (hu : u < 0) : T u = 1 := by
    have hit (x : Fin m → Bool) : I u x = 1 := by
      apply if_pos
      apply hu.trans_le
      exact Finset.sum_nonneg (fun i _ => by split <;> simp [hw i])
    simpa only [T, hit, mul_one] using normalized
  have collect : (∑ x : Fin m → Bool, B x *
      selectorScore (w a) (w b) (w c) (outsideLoad m w S c x)) =
      T 0 + 3*(T (w a+w b-w c)+T (w b)+T (w a)) + 9*T (w a+w b) := by
    dsimp only [selectorScore, T, I]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hsum : ∑ i ∈ S, w i = w a + w b := by rw [hS, Finset.sum_pair hab]
  rw [pair_split m w s S a b hab hS, hsum]
  change 64*(s^2*U 0 + s*(1-s)*(U (w a)+U (w b))+(1-s)^2*U (w a+w b)) =
      7 + 3*(∑ x : Fin m → Bool, B x *
        selectorScore (w a) (w b) (w c) (outsideLoad m w S c x))
  rw [collect, split_tail, split_tail, split_tail, split_tail,
    below (0-w c) (by linarith [hw a]), below (w a-w c) (by linarith),
    below (w b-w c) (by linarith)]
  dsimp only [s]
  ring

open Finset

/-- A uniform four-colouring gives the product Bernoulli(1/4) law in each bin. -/
theorem quarter_colour_average {m : ℕ} (g : (Fin m → Bool) → ℝ)
    (h : ∀ y : Fin m → Fin 4,
      12 ≤ ∑ c : Fin 4, g (fun i => decide (y i = c))) :
    3 ≤ ∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x := by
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


/-- The three marked coordinates are integrated against the quarter-biased product law.
The residual colour-score criterion propagates to each larger target bias. -/
theorem heavy_colour_transfer (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m))
    (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hp : 1/4 ≤ p) (hp' : p < 1)
    (g : (Fin m → Bool) → ℝ)
    (hid : 64 * (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) =
      7 + 3 * (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
        g x))
    (hscore : ∀ y : Fin m → Fin 4, 12 ≤ ∑ j : Fin 4,
      g (fun i => decide (y i = j))) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  let q := (1/4:ℝ)
  let z (x : Fin m → Bool) := ∑ i ∈ Sᶜ, if x i then w i else 0
  let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) < z x)
  have score := quarter_colour_average g hscore
  have base : q ≤ ∑ x : Fin m → Bool, (∏ i, if x i then q else 1-q) *
      (if f x then (1:ℝ) else 0) := by
    simp only [q, f, z, decide_eq_true_eq]
    linarith only [hid, score]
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

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem sortedTable : ∀ i j k l : Fin 6, i≤j → j≤k → k≤l →
    (![0,1,4,7,10,19] : Fin 6 → ℕ) i + (![0,1,4,7,10,19] : Fin 6 → ℕ) j + (![0,1,4,7,10,19] : Fin 6 → ℕ) k + (![0,1,4,7,10,19] : Fin 6 → ℕ) l < 12 →
    (i≤0 ∧ j≤0 ∧ k≤1 ∧ l≤4) ∨ (i≤0 ∧ j≤0 ∧ k≤2 ∧ l≤3) ∨
    (i≤1 ∧ j≤1 ∧ k≤1 ∧ l≤3) ∨ (i≤1 ∧ j≤1 ∧ k≤2 ∧ l≤2) := by decide

/-- Four ordered capacities cover every subcritical score, up to relabeling colors. -/
private theorem heavyCapacityClasses (s : Fin 4 → Fin 6) (hs : ∑ j, (![0,1,4,7,10,19] : Fin 6 → ℕ) (s j) < 12) :
    ∃ e : Equiv.Perm (Fin 4), (∀ j, s j ≤ (![0,0,1,4] : Fin 4 → Fin 6) (e j)) ∨ (∀ j, s j ≤ (![0,0,2,3] : Fin 4 → Fin 6) (e j)) ∨
      (∀ j, s j ≤ (![1,1,1,3] : Fin 4 → Fin 6) (e j)) ∨ (∀ j, s j ≤ (![1,1,2,2] : Fin 4 → Fin 6) (e j)) := by
  let e := Tuple.sort s
  let v := s ∘ e
  have hm : Monotone v := Tuple.monotone_sort s
  have he : (∑ j, (![0,1,4,7,10,19] : Fin 6 → ℕ) (v j)) = ∑ j, (![0,1,4,7,10,19] : Fin 6 → ℕ) (s j) := Equiv.sum_comp e (fun k => (![0,1,4,7,10,19] : Fin 6 → ℕ) (s k))
  have hh := he.trans_lt hs
  rw [Fin.sum_univ_four] at hh
  have hc := sortedTable (v 0) (v 1) (v 2) (v 3) (hm (by decide : (0:Fin 4)≤1))
    (hm (by decide : (1:Fin 4)≤2)) (hm (by decide : (2:Fin 4)≤3)) hh
  have transfer (c : Fin 4 → Fin 6) (h : ∀ j, v j ≤ c j) (j : Fin 4) : s j ≤ c (e.symm j) := by
    simpa [v] using h (e.symm j)
  refine ⟨e.symm, ?_⟩
  rcases hc with h | h | h | h
  · left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; right; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]

set_option maxHeartbeats 1200000 in
/-- Pointwise four-bin obstruction after exposing the two critical weights and one heavy
exterior weight. The threshold comparisons in the score are all strict, so the
capacities in the conclusion are closed. -/
theorem bad_heavy_profiles (a b d p : ℝ) (y : Fin 4 → ℝ)
    (hd : 0 ≤ d) (hdb : d ≤ b) (hba : b ≤ a) (hap : a ≤ p)
    (bad : (∑ j, ((if 0 < y j then (1:ℝ) else 0) +
      3*((if d < y j then 1 else 0)+(if b < y j then 1 else 0)+(if a < y j then 1 else 0)) +
      9*(if p < y j then 1 else 0))) < 12) :
    ∃ e : Equiv.Perm (Fin 4), (∀ j, y j ≤ ![0,0,d,p] (e j)) ∨
      (∀ j, y j ≤ ![0,0,b,a] (e j)) ∨ (∀ j, y j ≤ ![d,d,d,a] (e j)) ∨
      (∀ j, y j ≤ ![d,d,b,b] (e j)) := by
  let s (j : Fin 4) : Fin 6 := if p < y j then 5 else if a < y j then 4 else
    if b < y j then 3 else if d < y j then 2 else if 0 < y j then 1 else 0
  have step (j : Fin 4) : ((![0,1,4,7,10,19] (s j) : ℕ) : ℝ) =
      (if 0 < y j then (1:ℝ) else 0) +
      3*((if d < y j then 1 else 0)+(if b < y j then 1 else 0)+(if a < y j then 1 else 0)) +
      9*(if p < y j then 1 else 0) := by
    have cast (k : Fin 6) : ((![0,1,4,7,10,19] k : ℕ) : ℝ) = (![0,1,4,7,10,19] k : ℝ) := by
      fin_cases k <;> first | rfl | exact Nat.cast_zero | exact Nat.cast_one
    have t0 : (![0,1,4,7,10,19] (0:Fin 6) : ℝ) = 0 := rfl
    have t1 : (![0,1,4,7,10,19] (1:Fin 6) : ℝ) = 1 := rfl
    have t2 : (![0,1,4,7,10,19] (2:Fin 6) : ℝ) = 4 := rfl
    have t3 : (![0,1,4,7,10,19] (3:Fin 6) : ℝ) = 7 := rfl
    have t4 : (![0,1,4,7,10,19] (4:Fin 6) : ℝ) = 10 := rfl
    have t5 : (![0,1,4,7,10,19] (5:Fin 6) : ℝ) = 19 := rfl
    rw [cast]
    dsimp only [s]
    split_ifs <;> simp only [t0,t1,t2,t3,t4,t5] <;> linarith
  have bound (j : Fin 4) (k : Fin 6) (hk : k<5) (hjk : s j ≤ k) : y j ≤ ![0,d,b,a,p,p] k := by
    dsimp only [s] at hjk
    fin_cases k
    · change y j ≤ 0
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ d
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ b
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ a
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ p
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · exact False.elim ((by decide : ¬ (5 : Fin 6) < 5) hk)
  simp_rw [← step] at bad
  have hn : (∑ j, (![0,1,4,7,10,19] (s j) : ℕ)) < 12 := by exact_mod_cast bad
  obtain ⟨e,h⟩ := heavyCapacityClasses s hn
  refine ⟨e, ?_⟩
  rcases h with h | h | h | h
  · left
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 0,0,1,4 ] : Fin 4 → Fin 6) k) : y j ≤ ![0,0,d,p] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H
  · right; left
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 0,0,2,3 ] : Fin 4 → Fin 6) k) : y j ≤ ![0,0,b,a] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H
  · right; right; left
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 1,1,1,3 ] : Fin 4 → Fin 6) k) : y j ≤ ![d,d,d,a] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H
  · right; right; right
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 1,1,2,2 ] : Fin 4 → Fin 6) k) : y j ≤ ![d,d,b,b] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H

open Finset

/-- A deficient conditional score forces one of two explicit packings of the
remaining coordinates and a bias strictly above two sevenths. -/
theorem heavy_deficient (a b c p : ℝ) (y : Fin 4 → ℝ)
    (hs : a+b=p) (hb : 0<b) (hba : b≤a) (hac : a<c) (hcp : c<p) (hp : p<1/3)
    (ht : ∑ j, y j=1-p-c)
    (bad : (∑ j, ((if 0 < y j then (1:ℝ) else 0) +
      3*((if p-c < y j then 1 else 0)+(if b < y j then 1 else 0)+(if a < y j then 1 else 0)) +
      9*(if p < y j then 1 else 0))) < 12) :
    2/7 < p ∧ 1-3*p < b ∧
      ((2*c ≤ 5*p-1-b ∧ ∃ e : Equiv.Perm (Fin 4), ∀ j, y j ≤ ![p-c,p-c,p-c,a] (e j)) ∨
       (c ≤ 3*p-1+2*b ∧ ∃ e : Equiv.Perm (Fin 4), ∀ j, y j ≤ ![p-c,p-c,b,b] (e j))) := by
  obtain ⟨e,h⟩ := bad_heavy_profiles a b (p-c) p y (by linarith) (by linarith) hba (by linarith only [hs,hb]) bad
  have total (v : Fin 4 → ℝ) (h : ∀ j, y j ≤ v (e j)) : 1-p-c ≤ v 0 + v 1 + v 2 + v 3 := by
    have u := sum_le_sum (s := univ) (fun j _ => h j)
    rw [ht, Equiv.sum_comp e v, Fin.sum_univ_four] at u
    exact u
  rcases h with h | h | h | h
  · have u := total _ h
    change 1-p-c ≤ 0+0+(p-c)+p at u
    linarith
  · have u := total _ h
    change 1-p-c ≤ 0+0+b+a at u
    linarith
  · have u := total _ h
    change 1-p-c ≤ (p-c)+(p-c)+(p-c)+a at u
    refine ⟨by linarith, by linarith, Or.inl ⟨by linarith, e, h⟩⟩
  · have u := total _ h
    change 1-p-c ≤ (p-c)+(p-c)+b+b at u
    refine ⟨by linarith, by linarith, Or.inr ⟨by linarith, e, h⟩⟩


open Finset

/-- Removing both marked coordinates and the revealed exterior one leaves total mass 1-p-C. -/
theorem residual_load_sum {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (c : Fin m)
    (hc : c ∉ S) (htotal : ∑ i, w i = 1) (p : ℝ) (hs : ∑ i ∈ S, w i = p)
    (y : Fin m → Fin 4) :
    (∑ j : Fin 4, ∑ i ∈ Sᶜ.erase c, if y i = j then w i else 0) = 1-p-w c := by
  classical
  have hcomp := (Finset.sum_add_sum_compl S w).trans htotal
  have herase := Finset.sum_erase_add Sᶜ w (Finset.mem_compl.mpr hc)
  rw [hs] at hcomp
  rw [Finset.sum_comm]
  simpa using (show ∑ i ∈ Sᶜ.erase c, w i = 1 - p - w c by linarith)

/-- Reassigning bin labels realizes ordered capacities on the remaining coordinates. -/
theorem relabel_bins {m : ℕ} {w : Fin m → ℝ} {R : Finset (Fin m)} {y : Fin m → Fin 4}
    {cap : Fin 4 → ℝ} (e : Equiv.Perm (Fin 4))
    (h : ∀ j, (∑ i ∈ R, if y i = j then w i else 0) ≤ cap (e j)) :
    ∃ z : Fin m → Fin 4, ∀ j, (∑ i ∈ R, if z i = j then w i else 0) ≤ cap j := by
  refine ⟨fun i => e (y i), ?_⟩
  intro j
  simpa only [Equiv.apply_symm_apply, e.eq_symm_apply] using h (e.symm j)

/-- Any weight strictly above the critical pair's maximum gives a heaviest exterior witness. -/
theorem max_heavy {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hS : S = {a,b}) (hba : w b ≤ w a) (hheavy : ∃ i, w a < w i) :
    ∃ c, c ∉ S ∧ w a < w c ∧ ∀ i, w i ≤ w c := by
  classical
  obtain ⟨k, hk⟩ := hheavy
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image Finset.univ w ⟨k, Finset.mem_univ _⟩
  have hbig := hk.trans_le (hmax k (Finset.mem_univ _))
  refine ⟨c, ?_, hbig, fun i => hmax i (Finset.mem_univ _)⟩
  rw [hS]
  intro hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact (lt_irrefl _ hbig)
  · have hcb := Finset.mem_singleton.mp hc
    exact (not_lt_of_ge hba) (hcb ▸ hbig)

/-- At any bias in the merged range, failure forces these two explicit packing
problems for every chosen heavy exterior coordinate. -/
theorem heavy_obstruction {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hc : c ∉ S) (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < w b) (hba : w b ≤ w a) (hca : w a < w c)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a+w b) (hcp : w c < p)
    (hp : 1/4 ≤ p) (hp' : p < 1/3)
    (fail : ¬ p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) :
    2/7 < p ∧ 1-3*p < w b ∧
      ((2*w c ≤ 5*p-1-w b ∧ ∃ z : Fin m → Fin 4, ∀ j,
          (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤ ![p-w c,p-w c,p-w c,w a] j) ∨
       (w c ≤ 3*p-1+2*w b ∧ ∃ z : Fin m → Fin 4, ∀ j,
          (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤ ![p-w c,p-w c,w b,w b] j)) := by
  classical
  let score (z : ℝ) := (if 0 < z then (1:ℝ) else 0) +
    3*((if p-w c < z then 1 else 0)+(if w b < z then 1 else 0)+(if w a < z then 1 else 0)) +
    9*(if p < z then 1 else 0)
  let load (y : Fin m → Fin 4) (j : Fin 4) := ∑ i ∈ Sᶜ.erase c, if y i = j then w i else 0
  have ng : ¬ ∀ y : Fin m → Fin 4, 12 ≤ ∑ j, score (load y j) := by
    intro good
    apply fail
    let g (x : Fin m → Bool) := score (∑ i ∈ Sᶜ.erase c, if x i then w i else 0)
    apply heavy_colour_transfer m w S hw p hp (lt_trans hp' (by norm_num)) g
    · simpa only [g, score, hs] using triple_quarter m w S a b c hab hS hc hw hba hca
    · simpa only [g, load, decide_eq_true_eq] using good
  push Not at ng
  obtain ⟨y, bad⟩ := ng
  have hsum := residual_load_sum w S c hc htotal p (by simp [hS, hab, hs]) y
  obtain ⟨hr, hb', h | h⟩ :=
    heavy_deficient (w a) (w b) (w c) p (load y) hs.symm hb hba hca hcp hp' hsum bad
  · obtain ⟨hcut,e,he⟩ := h
    exact ⟨hr, hb', Or.inl ⟨hcut, relabel_bins (R := Sᶜ.erase c) (y := y) e he⟩⟩
  · obtain ⟨hcut,e,he⟩ := h
    exact ⟨hr, hb', Or.inr ⟨hcut, relabel_bins (R := Sᶜ.erase c) (y := y) e he⟩⟩

/-- The entire heavy-exterior case through bias 2/7. Only the ordering, total
mass, and a heavy exterior coordinate of weight below p are needed. -/
theorem heavy_through_two_sevenths {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hc : c ∉ S) (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < w b) (hba : w b ≤ w a) (hca : w a < w c)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a+w b) (hcp : w c < p)
    (hp : 1/4 ≤ p) (hr : p ≤ 2/7) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  by_contra fail
  have obstruction := heavy_obstruction w S a b c hab hS hc hw hb hba hca htotal p hs hcp hp
    (lt_of_le_of_lt hr (by norm_num)) fail
  exact (not_lt_of_ge hr) obstruction.1

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ m w S a b hab hS hba hm hw htotal p hp hp' hfar hsmall hspread hpartner
    hpack hheavy hcount hunits
  obtain ⟨c, hc, hca, hmax⟩ := max_heavy w S a b hS hba hheavy
  have hs : p = w a+w b := by simp [p,hS,hab]
  by_contra fail
  obtain ⟨hr,hb',h | h⟩ := heavy_obstruction w S a b c hab hS hc (fun i => (hw i).le)
    (hw b) hba hca htotal p hs (hsmall c) hp.le hp' fail
  · exact fail (h₁ m w S a b c hab hS hba hm hw htotal hr hp' hfar hsmall hspread hpartner
      hpack hc hca hmax hcount hunits hb' h.1 h.2)
  · exact fail (h₂ m w S a b c hab hS hba hm hw htotal hr hp' hfar hsmall hspread hpartner
      hpack hc hca hmax hcount hunits hb' h.1 h.2)

end OMA.R_arxiv_2606_30287_R2_H1_R1_H2_R1
