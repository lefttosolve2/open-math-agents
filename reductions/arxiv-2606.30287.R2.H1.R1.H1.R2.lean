import OMAReductions.R_arxiv_2606_30287_R2_H1_R1

/-!
A triangle of winning pairs in the upper strip of the weighted Bernoulli problem.
Suppose that two of the three pairs strictly exceed p and the third reaches p.
Conditioning on the three bits gives three single-success thresholds d ≤ b ≤ a.
Write r = 1-3p. The remaining mass is a+b+d+r. For d<r use four uniform
colors. For d≥r use two disjoint samples and thin the unused mass to get a
third sample with the same marginal law. A first moment bound on this last
load pays for every deficient score of the first two samples.

This extends the conditional sampling argument from PR 259445, including
the quarter-bias idea of PR 257734, to triangles without any threshold tie.
The proof is independent of both submissions.
-/

namespace OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R2
open Finset OMA.R_arxiv_2606_30287_R2 OMA.R_arxiv_2606_30287_R2_H1_R1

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
      (∀ i, i ∉ S → w i ≤ w b) →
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
      (∃ i, i ∉ S ∧ w b < w i) →
      (∀ i j, i ≠ a → j ≠ a → i ≠ j → w j ≤ w i →
        w i+w j < s ∨ (w i+w j = s ∧ w i = w a)) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem triangle {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (p : ℝ) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmax : w i ≤ p) (hj : w j ≤ w i) (hk : w k ≤ w j)
    (hpair : p ≤ w j+w k) (hstar : p < w i+w k) :
    p ≤ ∑ x : Fin m → Bool, (∏ l, if x l then p else 1-p) *
       (if p < ∑ l, if x l then w l else 0 then 1 else 0) := by
  let mass (u : ℝ) (x : Fin m → Bool) : ℝ :=
    ∏ i, if x i then u else 1-u

  let avg (u : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ := ∑ x, mass u x * f x

  let load (w : Fin m → ℝ) (E : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
    ∑ i ∈ E, if x i then w i else 0

  let hit (k x : ℝ) : ℝ := if k < x then 1 else 0

  let tail (u : ℝ) (w : Fin m → ℝ) (E : Finset (Fin m)) (k : ℝ) : ℝ :=
    avg u (fun x => hit k (load w E x))

  have hit_nn (k x : ℝ) : 0 ≤ hit k x := by unfold hit; split <;> norm_num

  have mass_nn {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (x : Fin m → Bool) :
      0 ≤ mass u x := by
    apply prod_nonneg
    intro i _
    split <;> linarith

  have total (u : ℝ) : ∑ x : Fin m → Bool, mass u x = 1 := by
    unfold mass
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then u else 1-u)]
    simp

  have tail_nn {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (w : Fin m → ℝ)
      (E : Finset (Fin m)) (k : ℝ) : 0 ≤ tail u w E k :=
    sum_nonneg fun x _ => mul_nonneg (mass_nn hu hu' x) (hit_nn _ _)

  have mean (u : ℝ) (w : Fin m → ℝ) (E : Finset (Fin m)) :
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

  /- A cut at k has probability at least (p-v)/(p+r) in a sample
  of bias p/(p+r) when the total exceeds k by enough to pay for v. -/
  have thin_bound {u p r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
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

  have marginal {A : Type} [Fintype A] (d : A → ℝ) (hd : ∑ a, d a = 1)
      (u : ℝ) (f : A → Bool) (hf : (∑ a, if f a then d a else 0) = u)
      (g : (Fin m → Bool) → ℝ) :
      (∑ x : Fin m → A, (∏ i, d (x i)) * g (fun i => f (x i))) = avg u g := by
    have hb := balanced_of_true d f u hd hf
    simpa only [hb, Function.comp_def, avg, mass] using
      (product_pushforward (I := Fin m) f d g).symm

  let bins (p : ℝ) (j : Fin 3) : ℝ := if j = 2 then 1-2*p else p

  let sel (j : Fin 3) (y : Fin m → Fin 3) (i : Fin m) : Bool := decide (y i = j)

  let unused (E : Finset (Fin m)) (y : Fin m → Fin 3) := E.filter (fun i => y i = 2)

  have bins_total (p : ℝ) : ∑ j, bins p j = 1 := by
    simp [Fin.sum_univ_three, bins]
    ring

  have third_law (p u : ℝ) (h : (1-2*p)*u = p) (w : Fin m → ℝ)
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

  /- The first two samples are disjoint. Conditional on them, the third
  is an independent thinning of the coordinates they missed. -/
  have two_and_one (p u : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/3)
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

  have delete (s : ℝ) (w : Fin m → ℝ) (E : Finset (Fin m)) (i : Fin m)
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

  have tail_full (s : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (E : Finset (Fin m)) (k : ℝ) (hk : k < 0) : tail s w E k = 1 := by
    have he (x : Fin m → Bool) : hit k (load w E x) = 1 := by
      apply if_pos
      apply hk.trans_le
      apply sum_nonneg
      intro i _
      split <;> simp [hw]
    simp only [tail, avg, he, mul_one, total]



  let score (a b d z : ℝ) : ℝ := hit d z + hit b z + hit a z + 2 * hit p z
  let H (a b d z : ℝ) : ℝ := score a b d z + hit (a+b-p) z
  let J (a b d z : ℝ) : ℝ := 3 * score a b d z + hit (a+b-p) z

  have levels {a b d : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (hp : a+b ≤ p)
      (z : ℝ) (hz : 0 ≤ z) :
      (H a b d z = 0 ∧ J a b d z = 0 ∧ z ≤ 0 ∧ a+b = p) ∨
      (H a b d z = 1 ∧ J a b d z = 1 ∧ z ≤ d) ∨
      (H a b d z = 2 ∧ J a b d z = 4 ∧ z ≤ b) ∨
      (H a b d z = 3 ∧ J a b d z = 7 ∧ z ≤ a) ∨
      (H a b d z = 4 ∧ J a b d z = 10 ∧ z ≤ p) ∨
      (H a b d z = 6 ∧ J a b d z = 16) := by
    unfold H J score hit
    split_ifs <;> first | (exfalso; linarith) | (norm_num <;> first | constructor <;> linarith | linarith)

  have pair_levels {a b d : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (hp : a+b ≤ p)
      (y z : ℝ) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) :
      let n := H a b d y + H a b d z
      let j := J a b d y + J a b d z
      (0 ≤ n ∧ 0 ≤ j ∧ y+z ≤ 0 ∧ a+b=p) ∨
      (1 ≤ n ∧ 1 ≤ j ∧ y+z ≤ d ∧ a+b=p) ∨
      (2 ≤ n ∧ 2 ≤ j ∧ y+z ≤ 2*d) ∨
      (2 ≤ n ∧ 4 ≤ j ∧ y+z ≤ b+d) ∨
      (3 ≤ n ∧ 7 ≤ j ∧ y+z ≤ a+d) ∨
      (4 ≤ n ∧ 8 ≤ j ∧ y+z ≤ a+b) ∨
      (5 ≤ n ∧ 11 ≤ j ∧ y+z ≤ p+d) ∨
      (5 ≤ n ∧ 12 ≤ j) := by
    dsimp only
    rcases levels hd hb ha hp y hy0 with ⟨hy,jy,ey,ep⟩|⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy,ey⟩|⟨hy,jy⟩ <;>
      rcases levels hd hb ha hp z hz0 with ⟨hz,jz,ez,eq⟩|⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz,ez⟩|⟨hz,jz⟩ <;>
      rw [hy, hz, jy, jz] <;> norm_num <;>
      repeat' first | (left; linarith) | (constructor <;> linarith) | linarith | right

  have four_scores {a b d : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (hp : a+b ≤ p)
      (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht' : 0 ≤ t)
      (hs : a+b+2*d < x+y+z+t) :
      12 ≤ J a b d x + J a b d y + J a b d z + J a b d t := by
    have h := pair_levels hd hb ha hp x y hx hy
    have k := pair_levels hd hb ha hp z t hz ht'
    rcases h with h|h|h|h|h|h|h|h <;> rcases k with k|k|k|k|k|k|k|k <;>
      linarith only [h,k,hs,hd,hb,ha]


  have remaining_scores {a b d r u : ℝ} (hp : a+b ≤ p) (ha : b ≤ a) (hb : d ≤ b)
      (hr : 0 < r) (hd : r ≤ d) (hu : 0 ≤ u) (hu' : u ≤ 1) (he : (p+r)*u = p)
      (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (R : Finset (Fin m)) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (hs : y+z+(∑ i ∈ R, w i) = a+b+d+r) :
      5 ≤ H a b d y + H a b d z + avg u (fun x => 3 * score a b d (load w R x)) := by
    let X := ∑ i ∈ R, w i
    let Q := tail u w R
    change y+z+X = a+b+d+r at hs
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
    have cases' : let n := H a b d y + H a b d z
                  (0 ≤ n ∧ y+z ≤ 0 ∧ a+b=p) ∨ (1 ≤ n ∧ y+z ≤ d ∧ a+b=p) ∨
                  (2 ≤ n ∧ y+z ≤ b+d) ∨ (3 ≤ n ∧ y+z ≤ a+d) ∨
                  (4 ≤ n ∧ y+z ≤ a+b) ∨ 5 ≤ n := by
      have hc := pair_levels hd0 hb ha hp y z hy hz
      dsimp only
      rcases hc with h|h|h|h|h|h|h|h
      · exact .inl ⟨h.1,h.2.2⟩
      · right; left; exact ⟨h.1,h.2.2⟩
      · right; right; left; exact ⟨h.1,by linarith only [h,hb]⟩
      · right; right; left; exact ⟨h.1,h.2.2⟩
      · right; right; right; left; exact ⟨h.1,h.2.2⟩
      · right; right; right; right; left; exact ⟨h.1,h.2.2⟩
      · exact .inr (.inr (.inr (.inr (.inr h.1))))
      · exact .inr (.inr (.inr (.inr (.inr h.1))))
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

  have collect (w : Fin m → ℝ) (E : Finset (Fin m)) (s a b d : ℝ) :
      avg s (fun x => score a b d (load w E x)) =
      tail s w E d + tail s w E b + tail s w E a + 2 * tail s w E p := by
    unfold avg score tail
    simp only [avg, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring

  have four_law (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (E : Finset (Fin m)) (g : ℝ → ℝ)
      (bound : ∀ x y z t : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ t → x+y+z+t = (∑ i ∈ E, w i) → 12 ≤ g x+g y+g z+g t) :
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
      have nn (j : Fin 4) : 0 ≤ L y j := by
        apply sum_nonneg
        intro i _
        split <;> simp [hw]
      exact mul_le_mul_of_nonneg_left (bound _ _ _ _ (nn 0) (nn 1) (nn 2) (nn 3) he) hb)
    simp_rw [mul_add, sum_add_distrib] at hs
    rw [← sum_mul, hn, one_mul, hm 0, hm 1, hm 2, hm 3] at hs
    linarith

  have low (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (E : Finset (Fin m)) {a b d : ℝ}
      (hd : 0 ≤ d) (hb : d ≤ b) (ha : b ≤ a) (hp : a+b ≤ p) (hm : a+b+2*d < ∑ i ∈ E, w i) :
      let T := tail (1/4) w E
      1-1/4 ≤ (1-1/4)*(T d + T b + T a + 2*T p) + (1/4)*T (a+b-p) := by
    have h := four_law w hw E (J a b d)
      (fun x y z t hx hy hz ht he => four_scores hd hb ha hp x y z t hx hy hz ht (hm.trans_eq he.symm))
    have hc : avg (1/4) (fun x => J a b d (load w E x)) =
        3 * avg (1/4) (fun x => score a b d (load w E x)) + tail (1/4) w E (a+b-p) := by
      simp only [avg, J, tail, mul_add, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    rw [hc, collect] at h
    dsimp only
    linarith

  have high (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (E : Finset (Fin m))
      {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hp : a+b ≤ p) (hp' : p < 1/3)
      (hd : 1-3*p ≤ d) (hm : (∑ i ∈ E, w i) = a+b+d+(1-3*p)) :
      let T := tail p w E
      1-p ≤ (1-p)*(T d + T b + T a + 2*T p) + p*T (a+b-p) := by
    have hp0 : 0 ≤ p := by linarith
    have hr : 0 < 1-3*p := by linarith
    have hden : 0 < 1-2*p := by linarith
    let u := p/(1-2*p)
    have he : (1-2*p)*u = p := by unfold u; field_simp
    have hu : 0 ≤ u := div_nonneg hp0 hden.le
    have hu' : u ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h := two_and_one p u hp0 hp'.le he w hw E (H a b d)
      (fun x => 3 * score a b d x) 5 (by
        intro y z R hy hz hs
        exact remaining_scores hp ha hb hr hd hu hu' (by linarith) w hw R y z hy hz (hs.trans hm))
    have hc : 2 * avg p (fun x => H a b d (load w E x)) +
        avg p (fun x => 3 * score a b d (load w E x)) =
        5 * avg p (fun x => score a b d (load w E x)) + 2 * tail p w E (a+b-p) := by
      simp only [avg, H, tail, mul_add, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    rw [hc, collect] at h
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-p by linarith),
      mul_nonneg (show 0 ≤ 7*p-2 by linarith) (tail_nn hp0 (by linarith) w E (a+b-p))]
  let I := (univ : Finset (Fin m)).erase i
  let L := I.erase j
  let E := L.erase k
  let a := p-w k
  let b := p-w j
  let d := p-w i
  have ha : b ≤ a := by unfold a b; linarith
  have hb : d ≤ b := by unfold d b; linarith
  have hd : 0 ≤ d := sub_nonneg.mpr hmax
  have hp : a+b ≤ p := by unfold a b; linarith
  have hjI : j ∈ I := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hkL : k ∈ L := mem_erase.mpr ⟨hjk.symm, mem_erase.mpr ⟨hik.symm, mem_univ _⟩⟩
  have hm : (∑ l ∈ E, w l) = a+b+d+(1-3*p) := by
    have ei : w i + ∑ l ∈ I, w l = 1 := (add_sum_erase univ w (mem_univ i)).trans ht
    have ej : w j + ∑ l ∈ L, w l = ∑ l ∈ I, w l := add_sum_erase I w hjI
    have ek : w k + ∑ l ∈ E, w l = ∑ l ∈ L, w l := add_sum_erase L w hkL
    unfold a b d
    linarith only [ei,ej,ek]
  have finish (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/3)
      (suff : let T := tail s w E
              1-s ≤ (1-s)*(T d + T b + T a + 2*T p) + s*T (a+b-p)) :
      s ≤ tail s w univ p := by
    have hq : 0 ≤ 1-s := by linarith
    have h0 := mul_le_mul_of_nonneg_left suff (mul_nonneg hs.le hq)
    have h1 := mul_nonneg (mul_nonneg (sq_nonneg (1-s)) (show 0 ≤ 1-3*s by linarith))
      (tail_nn hs.le (by linarith) w E p)
    have ti (v : ℝ) : tail s w univ v = s * tail s w I (v-w i) + (1-s)*tail s w I v :=
      delete s w univ i (mem_univ _) v
    have tj (v : ℝ) : tail s w I v = s * tail s w L (v-w j) + (1-s)*tail s w L v :=
      delete s w I j hjI v
    have tk (v : ℝ) : tail s w L v = s * tail s w E (v-w k) + (1-s)*tail s w E v :=
      delete s w L k hkL v
    rw [ti, tj, tj, tk, tk, tk, tk,
      tail_full s w hw _ _ (show p-w i-w j-w k < 0 by linarith [hw j]),
      tail_full s w hw _ _ (show p-w i-w j < 0 by linarith),
      tail_full s w hw _ _ (show p-w i-w k < 0 by linarith),
      show p-w j-w k = a+b-p by unfold a b; ring]
    change s ≤ s * (s * (s * 1 + (1-s)*1) + (1-s)*(s * 1 + (1-s)*tail s w E d)) +
      (1-s)*(s*(s*tail s w E (a+b-p)+(1-s)*tail s w E b) +
        (1-s)*(s*tail s w E a+(1-s)*tail s w E p))
    linarith only [h0,h1]
  by_cases h : d < 1-3*p
  · have hsmall := low w hw E hd hb ha hp (by linarith)
    have base := finish (1/4) (by norm_num) (by norm_num) hsmall
    let f (x : Fin m → Bool) := decide (p < load w univ x)
    have mono : Monotone f := by
      intro x y he
      have hxy : load w univ x ≤ load w univ y := by
        apply sum_le_sum
        intro l _
        have hh := he l
        cases hx : x l <;> cases hy : y l <;> simp [hx, hy, hw] at hh ⊢
        exact ((by decide : ¬ true ≤ false) hh).elim
      by_cases hx : p < load w univ x
      · simp [f,hx,hx.trans_le hxy]
      · simp [f,hx]
    have hbase : 1/4 ≤ ∑ x, (∏ l, if x l then (1/4:ℝ) else 1-1/4) *
        (if f x then (1:ℝ) else 0) := by
      simpa only [f, decide_eq_true_eq, tail, avg, mass, hit] using base
    have raised := increasing_event_bound (by norm_num : (0:ℝ) < 1/4) lo (by linarith) f mono hbase
    simp only [f, decide_eq_true_eq, load] at raised
    exact raised
  · exact finish p (by linarith) hi.le (high w hw E ha hb hp hi (le_of_not_gt h) hm)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2_H1_R1.H1 := by
  intro small star m w S a b hab hS hba hm hw ht s lo hi far light spread partners packed top peel units
  by_cases h : ∀ i, i ∉ S → w i ≤ w b
  · exact small m w S a b hab hS hba hm hw ht lo hi far light spread partners packed top peel units h
  push Not at h
  by_cases residual : ∀ i j, i ≠ a → j ≠ a → i ≠ j → w j ≤ w i →
      w i+w j < s ∨ (w i+w j = s ∧ w i = w a)
  · exact star m w S a b hab hS hba hm hw ht lo hi far light spread partners packed top peel units h residual
  push Not at residual
  obtain ⟨i,j,hi',hj',hne,hji,hij,he⟩ := residual
  have hag : s < w a+w j := by
    by_contra! hle
    have eq : w i+w j = s := by linarith [top i]
    exact (he eq) (by linarith [top i])
  have good := triangle w (fun l => (hw l).le) ht s lo.le hi a i j hi'.symm hj'.symm hne
    (light a).le (top i) hji hij hag
  apply good.trans
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun l _ => by split <;> linarith)
  have heq : (∑ l ∈ S, if x l then 0 else w l) + (∑ l ∈ S, if x l then w l else 0) = s := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    cases x l <;> simp
  have add := sum_add_sum_compl S (fun l => if x l then w l else 0)
  split_ifs <;> linarith

end OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R2
