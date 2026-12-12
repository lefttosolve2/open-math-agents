import OMAReductions.R_arxiv_2606_30287_R2_H1_R1

/-!
A strict threshold for a critical pair and a heavier coordinate.
We use two disjoint samples, and sample the unused coordinates a third time.
The third sample has the same marginal law as each of the first two.
Write a+b=p, c>a≥b, d=p-c, r=1-3p. The remaining mass is p+d+r.
When d≥r, the first two loads force one of five lower bounds on the
remaining mass. A first moment bound on its thinning pays the deficit.
For d<r we use the quarter-bias argument of @shalunov, PR 257734,
with a two-bin capacity calculation. The high-bias proof uses no
assumptions on the exterior weights beyond their sign and sum.
-/

noncomputable section
namespace Exterior
open Finset OMA.R_arxiv_2606_30287_R2 OMA.R_arxiv_2606_30287_R2_H1_R1
variable {m : ℕ}

def mass (u : ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i, if x i then u else 1-u

def avg (u : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ := ∑ x, mass u x * f x

def load (w : Fin m → ℝ) (E : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∑ i ∈ E, if x i then w i else 0

def hit (k x : ℝ) : ℝ := if k < x then 1 else 0

def tail (u : ℝ) (w : Fin m → ℝ) (E : Finset (Fin m)) (k : ℝ) : ℝ :=
  avg u (fun x => hit k (load w E x))

lemma hit_nn (k x : ℝ) : 0 ≤ hit k x := by unfold hit; split <;> norm_num

lemma mass_nn {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (x : Fin m → Bool) :
    0 ≤ mass u x := by
  apply prod_nonneg
  intro i _
  split <;> linarith

lemma total (u : ℝ) : ∑ x : Fin m → Bool, mass u x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then u else 1-u)]
  simp

lemma tail_nn {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (w : Fin m → ℝ)
    (E : Finset (Fin m)) (k : ℝ) : 0 ≤ tail u w E k :=
  sum_nonneg fun x _ => mul_nonneg (mass_nn hu hu' x) (hit_nn _ _)

lemma mean (u : ℝ) (w : Fin m → ℝ) (E : Finset (Fin m)) :
    avg u (load w E) = u * ∑ i ∈ E, w i := by
  unfold avg load
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h := (integrate_coord u i (fun _ => w i) (fun _ _ => rfl)).1
  change (∑ x, mass u x * ((if x i then 1 else 0) * w i)) =
    u * ∑ x, mass u x * w i at h
  rw [← sum_mul, total, one_mul] at h
  rw [← h]
  apply sum_congr rfl
  intro x _
  cases x i <;> simp

/-- A cut at k has probability at least (p-v)/(p+r) in a sample
of bias p/(p+r) when the total exceeds k by enough to pay for v. -/
lemma thin_bound {u p r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hr : 0 < r) (hp : 0 < p) (hrel : (p+r)*u = p)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (E : Finset (Fin m))
    (k v : ℝ) (hk : k < ∑ i ∈ E, w i)
    (hv : r*k ≤ v*((∑ i ∈ E, w i)-k)) :
    p-v ≤ (p+r) * tail u w E k := by
  let t := ∑ i ∈ E, w i
  have bound : avg u (load w E) ≤ k + (t-k)*tail u w E k := by
    calc
      _ ≤ ∑ x, mass u x * (k + (t-k)*hit k (load w E x)) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (mass_nn hu hu' x)
        unfold hit
        split
        · rw [mul_one, add_sub_cancel]
          apply sum_le_sum
          intro i _
          split <;> simp [hw]
        · linarith
      _ = _ := by
        unfold tail avg
        simp_rw [mul_add, sum_add_distrib]
        rw [← sum_mul, total, one_mul, mul_sum]
        congr 1
        apply sum_congr rfl
        intro x _
        ring
  rw [mean] at bound
  apply le_of_mul_le_mul_left _ (show 0 < t-k by exact sub_pos.mpr hk)
  change r*k ≤ v*(t-k) at hv
  change u*t ≤ _ at bound
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ p+r by linarith),
    congrArg (fun z : ℝ => z*t) hrel, hv]

lemma marginal {A : Type} [Fintype A] (d : A → ℝ) (hd : ∑ a, d a = 1)
    (u : ℝ) (f : A → Bool) (hf : (∑ a, if f a then d a else 0) = u)
    (g : (Fin m → Bool) → ℝ) :
    (∑ x : Fin m → A, (∏ i, d (x i)) * g (fun i => f (x i))) = avg u g := by
  have hb := balanced_of_true d f u hd hf
  simpa only [hb, Function.comp_def, avg, mass] using
    (product_pushforward (I := Fin m) f d g).symm

def bins (p : ℝ) (j : Fin 3) : ℝ := if j = 2 then 1-2*p else p

def sel (j : Fin 3) (y : Fin m → Fin 3) (i : Fin m) : Bool := decide (y i = j)

def unused (E : Finset (Fin m)) (y : Fin m → Fin 3) := E.filter (fun i => y i = 2)

lemma bins_total (p : ℝ) : ∑ j, bins p j = 1 := by
  simp [Fin.sum_univ_three, bins]
  ring

lemma third_law (p u : ℝ) (h : (1-2*p)*u = p) (w : Fin m → ℝ)
    (E : Finset (Fin m)) (g : ℝ → ℝ) :
    (∑ y : Fin m → Fin 3, (∏ i, bins p (y i)) *
      avg u (fun x => g (load w (unused E y) x))) =
      avg p (fun x => g (load w E x)) := by
  let coin (b : Bool) := if b then u else 1-u
  let d (a : Fin 3 × Bool) := bins p a.1 * coin a.2
  let f (a : Fin 3 × Bool) := decide (a.1 = 2) && a.2
  have hd : ∑ a, d a = 1 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, d, bins, coin]
    ring
  have hf : (∑ a, if f a then d a else 0) = p := by
    simpa [f, Fintype.sum_prod_type, Fin.sum_univ_three, d, bins, coin] using h
  rw [← marginal d hd p f hf (fun x => g (load w E x))]
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 3) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change _ = (∏ i, bins p (y i) * coin (x i)) *
    g (load w E (fun i => decide (y i = 2) && x i))
  rw [prod_mul_distrib, mul_assoc]
  have he : load w E (fun i => decide (y i = 2) && x i) = load w (unused E y) x := by
    unfold load unused
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h2 : y i = 2 <;> simp [h2]
  rw [he]
  rfl

/-- The first two samples are disjoint. Conditional on them, the third
is an independent thinning of the coordinates they missed. -/
lemma two_and_one (p u : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/3)
    (h : (1-2*p)*u = p) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : Finset (Fin m)) (f g : ℝ → ℝ) (L : ℝ)
    (bound : ∀ (y z : ℝ) (R : Finset (Fin m)), 0 ≤ y → 0 ≤ z →
      y+z+(∑ i ∈ R, w i) = ∑ i ∈ E, w i →
      L ≤ f y + f z + avg u (fun x => g (load w R x))) :
    L ≤ 2 * avg p (fun x => f (load w E x)) + avg p (fun x => g (load w E x)) := by
  let b (y : Fin m → Fin 3) := ∏ i, bins p (y i)
  have hn : ∑ y, b y = 1 := by
    unfold b
    rw [← Fintype.prod_sum, bins_total]
    simp
  have hm (j : Fin 3) (hj : j ≠ 2) :
      ∑ y, b y * f (load w E (sel j y)) = avg p (fun x => f (load w E x)) := by
    exact marginal (bins p) (bins_total p) p (fun k => decide (k = j))
      (by simp [bins, hj]) (fun x => f (load w E x))
  have hs := sum_le_sum (s := univ) (fun (y : Fin m → Fin 3) _ => by
    have nonneg (j : Fin 3) : 0 ≤ load w E (sel j y) := by
      apply sum_nonneg
      intro i _
      split <;> simp [hw]
    have he : load w E (sel 0 y)+load w E (sel 1 y)+(∑ i ∈ unused E y, w i) =
        ∑ i ∈ E, w i := by
      unfold load unused
      rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold sel
      generalize y i = j
      fin_cases j <;> simp
    have hb : 0 ≤ b y := by
      apply prod_nonneg
      intro i _
      unfold bins
      split <;> linarith
    exact mul_le_mul_of_nonneg_left (bound _ _ _ (nonneg 0) (nonneg 1) he) hb)
  simp_rw [mul_add, sum_add_distrib] at hs
  rw [← sum_mul, hn, one_mul, hm 0 (by decide), hm 1 (by decide)] at hs
  rw [two_mul, ← third_law p u h w E g]
  exact hs

def score (a b d z : ℝ) : ℝ :=
  hit d z + hit b z + hit a z + 2 * hit (a+b) z

def H (a b d z : ℝ) : ℝ := score a b d z + hit 0 z
def J (a b d z : ℝ) : ℝ := 3 * score a b d z + hit 0 z

lemma levels {a b d : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (z : ℝ) :
    (H a b d z = 0 ∧ J a b d z = 0 ∧ z ≤ 0) ∨
    (H a b d z = 1 ∧ J a b d z = 1 ∧ z ≤ d) ∨
    (H a b d z = 2 ∧ J a b d z = 4 ∧ z ≤ b) ∨
    (H a b d z = 3 ∧ J a b d z = 7 ∧ z ≤ a) ∨
    (H a b d z = 4 ∧ J a b d z = 10 ∧ z ≤ a+b) ∨
    (H a b d z = 6 ∧ J a b d z = 16) := by
  unfold H J score hit
  split_ifs <;> first | (exfalso; linarith) | (norm_num <;> linarith)

set_option maxHeartbeats 2400000 in
lemma pair_levels {a b d : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (y z : ℝ) :
    let n := H a b d y + H a b d z
    let j := J a b d y + J a b d z
    ((0 ≤ n ∧ y+z ≤ 0) ∨ (1 ≤ n ∧ y+z ≤ d) ∨
      (2 ≤ n ∧ y+z ≤ b+d) ∨ (3 ≤ n ∧ y+z ≤ a+d) ∨ (4 ≤ n ∧ y+z ≤ a+b) ∨ 5 ≤ n) ∧
    ((0 ≤ j ∧ y+z ≤ 0) ∨ (1 ≤ j ∧ y+z ≤ d) ∨ (2 ≤ j ∧ y+z ≤ 2*d) ∨
      (4 ≤ j ∧ y+z ≤ b+d) ∨ (7 ≤ j ∧ y+z ≤ a+d) ∨ (8 ≤ j ∧ y+z ≤ a+b) ∨
      (11 ≤ j ∧ y+z ≤ a+b+d) ∨ 12 ≤ j) := by
  dsimp only
  rcases levels hd hb ha y with ⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy⟩ <;>
    rcases levels hd hb ha z with ⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz⟩ <;>
    rw [hy, hz, jy, jz] <;> constructor <;> norm_num <;> first | linarith | (repeat' first | (left; linarith) | right | linarith)

set_option maxHeartbeats 2000000 in
lemma four_scores {a b d : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a)
    (x y z t : ℝ) (hs : a+b+2*d < x+y+z+t) :
    12 ≤ J a b d x + J a b d y + J a b d z + J a b d t := by
  have h := (pair_levels hd hb ha x y).2
  have k := (pair_levels hd hb ha z t).2
  rcases h with h|h|h|h|h|h|h|h <;> rcases k with k|k|k|k|k|k|k|k <;> linarith

/-- Five cases according to the two observed loads. In each case a
first moment bound suffices for the three-times-weighted last sample. -/
lemma remaining_scores {a b d p r u : ℝ} (hp : a+b = p) (ha : b ≤ a) (hb : d ≤ b)
    (hr : 0 < r) (hd : r ≤ d) (hu : 0 ≤ u) (hu' : u ≤ 1) (he : (p+r)*u = p)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (R : Finset (Fin m)) (y z : ℝ)
    (hs : y+z+(∑ i ∈ R, w i) = p+d+r) :
    5 ≤ H a b d y + H a b d z + avg u (fun x => 3 * score a b d (load w R x)) := by
  let X := ∑ i ∈ R, w i
  let Q := tail u w R
  change y+z+X = p+d+r at hs
  have hp0 : 0 < p := by linarith
  have hn (k : ℝ) : 0 ≤ Q k := tail_nn hu hu' w R k
  have one (k : ℝ) (hk : 0 ≤ k) (hx : k+r ≤ X) : p-k ≤ (p+r)*Q k :=
    thin_bound hu hu' hr hp0 he w hw R k k (by change k < X; linarith)
      (by change r*k ≤ k*(X-k); nlinarith)
  have half (k : ℝ) (hk : 0 ≤ k) (hx : k+2*r ≤ X) : p-k/2 ≤ (p+r)*Q k :=
    thin_bound hu hu' hr hp0 he w hw R k (k/2) (by change k < X; linarith)
      (by change r*k ≤ k/2*(X-k); nlinarith)
  have ht : avg u (fun x => 3 * score a b d (load w R x)) =
      3 * (Q d + Q b + Q a + 2 * Q p) := by
    unfold score
    rw [hp]
    dsimp only [Q, tail, avg]
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [ht]
  have hnn (k : ℝ) : 0 ≤ (p+r) * Q k := mul_nonneg (by linarith) (hn k)
  have hd0 : 0 ≤ d := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hpr : 0 < p+r := by linarith
  have cases' := (pair_levels hd0 hb ha y z).1
  apply le_of_mul_le_mul_left _ hpr
  rcases cases' with ⟨h,hc⟩|⟨h,hc⟩|⟨h,hc⟩|⟨h,hc⟩|⟨h,hc⟩|h
  · linarith [mul_le_mul_of_nonneg_left h hpr.le, one d hd0 (by linarith),
      one b hb0 (by linarith), one a ha0 (by linarith), half p hp0.le (by linarith)]
  · linarith [mul_le_mul_of_nonneg_left h hpr.le, half d hd0 (by linarith),
      half b hb0 (by linarith), one a ha0 (by linarith), hnn p]
  · linarith [mul_le_mul_of_nonneg_left h hpr.le, one d hd0 (by linarith),
      one b hb0 (by linarith), one a ha0 (by linarith), hnn p]
  · linarith [mul_le_mul_of_nonneg_left h hpr.le, one d hd0 (by linarith),
      one b hb0 (by linarith), hnn a, hnn p]
  · linarith [mul_le_mul_of_nonneg_left h hpr.le, one d hd0 (by linarith),
      hnn b, hnn a, hnn p]
  · linarith [mul_le_mul_of_nonneg_left h hpr.le, hnn d, hnn b, hnn a, hnn p]

lemma collect (w : Fin m → ℝ) (E : Finset (Fin m)) (p a b d : ℝ) :
    avg p (fun x => score a b d (load w E x)) =
    tail p w E d + tail p w E b + tail p w E a + 2 * tail p w E (a+b) := by
  unfold avg score tail
  simp only [avg, mul_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

lemma four_law (w : Fin m → ℝ) (E : Finset (Fin m)) (g : ℝ → ℝ)
    (bound : ∀ x y z t : ℝ, x+y+z+t = (∑ i ∈ E, w i) → 12 ≤ g x+g y+g z+g t) :
    3 ≤ avg (1/4) (fun x => g (load w E x)) := by
  let d := fun _ : Fin 4 => (1/4:ℝ)
  let b (y : Fin m → Fin 4) := ∏ i, d (y i)
  let L (y : Fin m → Fin 4) (j : Fin 4) := load w E (fun i => decide (y i = j))
  have hd : ∑ j, d j = 1 := by norm_num [d]
  have hn : ∑ y, b y = 1 := by
    unfold b
    rw [← Fintype.prod_sum, hd]
    simp
  have hm (j : Fin 4) :
      ∑ y, b y * g (L y j) = avg (1/4) (fun x => g (load w E x)) :=
    marginal d hd (1/4) (fun k => decide (k = j)) (by simp [d]) (fun x => g (load w E x))
  have hs := sum_le_sum (s := univ) (fun (y : Fin m → Fin 4) _ => by
    have he : L y 0 + L y 1 + L y 2 + L y 3 = ∑ i ∈ E, w i := by
      unfold L load
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [decide_eq_true_eq]
      generalize y i = j
      fin_cases j <;> simp
    have hb : 0 ≤ b y := prod_nonneg (fun _ _ => by norm_num [d])
    exact mul_le_mul_of_nonneg_left (bound _ _ _ _ he) hb)
  simp_rw [mul_add, sum_add_distrib] at hs
  rw [← sum_mul, hn, one_mul, hm 0, hm 1, hm 2, hm 3] at hs
  linarith

lemma low (w : Fin m → ℝ) (E : Finset (Fin m)) {a b d : ℝ}
    (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (hm : a+b+2*d < ∑ i ∈ E, w i) :
    let T := tail (1/4) w E
    1-1/4 ≤ (1-1/4)*(T d + T b + T a + 2*T (a+b)) + (1/4)*T 0 := by
  have h := four_law w E (J a b d)
    (fun x y z t he => four_scores hd hb ha x y z t (hm.trans_eq he.symm))
  have hc : avg (1/4) (fun x => J a b d (load w E x)) =
      3 * avg (1/4) (fun x => score a b d (load w E x)) + tail (1/4) w E 0 := by
    simp only [avg, J, tail, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [hc, collect] at h
  dsimp only
  linarith

lemma high (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (E : Finset (Fin m))
    {a b d p : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hp : a+b = p) (hp' : p < 1/3)
    (hd : 1-3*p ≤ d) (hm : (∑ i ∈ E, w i) = p+d+(1-3*p)) :
    let T := tail p w E
    1-p ≤ (1-p)*(T d + T b + T a + 2*T (a+b)) + p*T 0 := by
  have hp0 : 0 ≤ p := by linarith
  have hr : 0 < 1-3*p := by linarith
  have hden : 0 < 1-2*p := by linarith
  let u := p/(1-2*p)
  have he : (1-2*p)*u = p := by unfold u; field_simp
  have hu : 0 ≤ u := div_nonneg hp0 hden.le
  have hu' : u ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h := two_and_one p u hp0 hp'.le he w hw E (H a b d)
    (fun x => 3 * score a b d x) 5 (by
      intro y z R _ _ hs
      exact remaining_scores hp ha hb hr hd hu hu' (by linarith) w hw R y z (hs.trans hm))
  have hc : 2 * avg p (fun x => H a b d (load w E x)) +
      avg p (fun x => 3 * score a b d (load w E x)) =
      5 * avg p (fun x => score a b d (load w E x)) + 2 * tail p w E 0 := by
    simp only [avg, H, tail, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [hc, collect] at h
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-p by linarith),
    mul_nonneg (show 0 ≤ 7*p-2 by linarith) (tail_nn hp0 (by linarith) w E 0)]

def goalSum (s : ℝ) (w : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  avg s (fun x => hit (∑ i ∈ S, if x i then 0 else w i) (load w Sᶜ x))

lemma delete (s : ℝ) (w : Fin m → ℝ) (E : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ E) (k : ℝ) :
    tail s w E k = s * tail s w (E.erase i) (k-w i) + (1-s) * tail s w (E.erase i) k := by
  let F (t : ℝ) (x : Fin m → Bool) := hit t (load w (E.erase i) x)
  have he (t : ℝ) (x : Fin m → Bool) (v : Bool) : F t (Function.update x i v) = F t x := by
    unfold F load
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h₁ := (integrate_coord s i _ (he (k-w i))).1
  have h₀ := (integrate_coord s i _ (he k)).2
  unfold tail avg mass
  rw [← h₁, ← h₀, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have split : load w E x = (if x i then w i else 0) + load w (E.erase i) x :=
    (add_sum_erase E _ hi).symm
  dsimp only
  rw [split, ← mul_add]
  cases x i <;> simp [F, hit, sub_lt_iff_lt_add', add_comm]

lemma tail_full (s : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : Finset (Fin m)) (k : ℝ) (hk : k < 0) : tail s w E k = 1 := by
  have he (x : Fin m → Bool) : hit k (load w E x) = 1 := by
    apply if_pos
    apply hk.trans_le
    apply sum_nonneg
    intro i _
    split <;> simp [hw]
  simp only [tail, avg, he, mul_one, total]

/-- Conditioning on the three coordinates leaves four nontrivial cuts
and the additional event that at least one exterior bit succeeds. -/
lemma triple_tail (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/3)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset (Fin m)) (a b c : Fin m) (hab : a ≠ b) (hS : S = {a,b})
    (hc : c ∉ S) (hba : w b ≤ w a) (hca : w a < w c)
    (suff : let T := tail s w (Sᶜ.erase c)
            1-s ≤ (1-s)*(T (w a+w b-w c) + T (w b) + T (w a) + 2*T (w a+w b)) + s*T 0) :
    s ≤ goalSum s w S := by
  let T := tail s w (Sᶜ.erase c)
  have hq : 0 ≤ 1-s := by linarith
  have h0 := mul_le_mul_of_nonneg_left suff (mul_nonneg hs.le hq)
  have h1 := mul_nonneg (mul_nonneg (sq_nonneg (1-s)) (show 0 ≤ 1-3*s by linarith))
    (tail_nn hs.le (by linarith) w (Sᶜ.erase c) (w a+w b))
  have hsS : ∑ i ∈ S, w i = w a + w b := by rw [hS, sum_pair hab]
  have hsplit : goalSum s w S =
      s^2*tail s w Sᶜ 0 +
      s*(1-s)*(tail s w Sᶜ (w a)+tail s w Sᶜ (w b)) +
      (1-s)^2*tail s w Sᶜ (w a+w b) := by
    have h := pair_split m w s S a b hab hS
    rw [hsS] at h
    exact h
  have hh := delete s w Sᶜ c (mem_compl.mpr hc)
  rw [hsplit, hh 0, hh (w a), hh (w b), hh (w a+w b),
    tail_full s w hw _ _ (show 0-w c < 0 by linarith [hw a]),
    tail_full s w hw _ _ (show w a-w c < 0 by linarith),
    tail_full s w hw _ _ (show w b-w c < 0 by linarith)]
  linarith only [h0,h1]

lemma raise_bias {s p : ℝ} (hs : 0 < s) (hle : s ≤ p) (hp : p < 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin m))
    (h : s ≤ goalSum s w S) : p ≤ goalSum p w S := by
  let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) < load w Sᶜ x)
  have mono : Monotone f := by
    intro x y he
    have order (i : Fin m) :
        (if y i then 0 else w i) ≤ (if x i then 0 else w i) ∧
        (if x i then w i else 0) ≤ (if y i then w i else 0) := by
      have hh := he i
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy, hw] at hh ⊢
      exact ((by decide : ¬ true ≤ false) hh).elim
    have h₁ := sum_le_sum (s := S) (fun i _ => (order i).1)
    have h₂ : load w Sᶜ x ≤ load w Sᶜ y := sum_le_sum (fun i _ => (order i).2)
    by_cases hx : (∑ i ∈ S, if x i then 0 else w i) < load w Sᶜ x
    · simp [f, hx, lt_of_le_of_lt h₁ (hx.trans_le h₂)]
    · simp [f, hx]
  have hbase : s ≤ ∑ x, (∏ i, if x i then s else 1-s) *
      (if f x then (1:ℝ) else 0) := by simpa only [f, decide_eq_true_eq, goalSum, avg, mass, hit] using h
  simpa only [f, decide_eq_true_eq, goalSum, avg, mass, hit] using increasing_event_bound hs hle hp f mono hbase

/-- The heavy exterior case in all dimensions, including the upper end
of the strip. Only nonnegativity and total mass are needed of the tail. -/
theorem heavy (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (S : Finset (Fin m)) (a b c : Fin m) (hab : a ≠ b) (hS : S = {a,b})
    (hba : w b ≤ w a) (hca : w a < w c) (hc : w c ≤ w a+w b)
    (p : ℝ) (hp : w a+w b = p) (lo : 1/4 ≤ p) (hi : p < 1/3) :
    p ≤ goalSum p w S := by
  have hcS : c ∉ S := by
    rw [hS, mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> linarith
  let d := w a+w b-w c
  have hd : 0 ≤ d := sub_nonneg.mpr hc
  have hb : d ≤ w b := by unfold d; linarith
  have hm : (∑ i ∈ Sᶜ.erase c, w i) = p+d+(1-3*p) := by
    have h₀ := add_sum_erase Sᶜ w (mem_compl.mpr hcS)
    have h₁ := sum_add_sum_compl S w
    have h₂ : (∑ i ∈ S, w i) = p := by rw [hS, sum_pair hab, hp]
    unfold d
    linarith
  by_cases h : d < 1-3*p
  · apply raise_bias (by norm_num : (0:ℝ) < 1/4) lo (by linarith) w hw S
    apply triple_tail _ (by norm_num) (by norm_num) w hw S a b c hab hS hcS hba hca
    exact low w _ hd hb hba (by linarith)
  · apply triple_tail _ (by linarith) hi.le w hw S a b c hab hS hcS hba hca
    exact high w hw _ hba hb hp hi (le_of_not_gt h) hm

end Exterior

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H1_R1.H2 := by
  intro m w S a b hab hS hba _ hw ht s lo hi _ light _ _ _ heavier _ _
  obtain ⟨c,hc⟩ := heavier
  have hp : w a+w b = s := by unfold s; rw [hS, Finset.sum_pair hab]
  exact Exterior.heavy w (fun i => (hw i).le) ht S a b c hab hS hba hc
    ((light c).le.trans_eq hp.symm) s hp lo.le hi
