import OMAStatements.S_mo_475234

namespace OMA.Aux
open Finset

def f : ℕ → ℕ → Bool → ℕ
  | 0, d, _ => if d = 0 then 1 else 0
  | n+1, 0, e => if e then f n 0 e else 0
  | n+1, d+1, e => (if e then f n (d+1) e else 0) + f n d (!e)

lemma f_lt : ∀ n d e, n < d → f n d e = 0 := by
  intro n
  induction n with
  | zero => intro d e h; simp [f]; omega
  | succ n ih =>
    intro d e h
    cases d with
    | zero => omega
    | succ d =>
      simp only [f]
      rw [ih d (!e) (by omega)]
      cases e <;> simp [ih (d+1) _ (by omega)]

lemma f_zero_true : ∀ n, f n 0 true = 1 := by
  intro n; induction n with
  | zero => simp [f]
  | succ n ih => simp [f, ih]

lemma f_zero_false_succ (n : ℕ) : f (n+1) 0 false = 0 := by simp [f]

lemma f_rec_false (n d : ℕ) : f (n+1) (d+1) false = f n d true := by simp [f]
lemma f_rec_true (n d : ℕ) : f (n+1) (d+1) true = f n (d+1) true + f n d false := by simp [f]

lemma f_closed : ∀ k : ℕ,
    (∀ w, f (w + 2*k) (2*k) true = (k+w).choose k) ∧
    (∀ w, f (w + (2*k+1)) (2*k+1) false = (k+w).choose k) ∧
    (∀ w, f (w + (2*k+1)) (2*k+1) true = (k+w).choose k) ∧
    (∀ w, f (w + (2*k+2)) (2*k+2) false = (k+w).choose k) := by
  intro k
  induction k with
  | zero =>
    have hb1 : ∀ w, f (w + (2*0+1)) (2*0+1) true = (0+w).choose 0 := by
      intro w
      induction w with
      | zero => simp [f]
      | succ w ih =>
        have := f_rec_true (w+1) 0
        simp only [Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right] at ih ⊢
        rw [show w + 1 + 1 = (w+1) + 1 by omega, this, f_zero_false_succ]
        simpa using ih
    refine ⟨fun w => by simp [f_zero_true], fun w => ?_, hb1, fun w => ?_⟩
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right]
      rw [f_rec_false, f_zero_true]
    · have := hb1 w
      simp only [Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right] at this ⊢
      rw [show w + 2 = (w + 1) + 1 by omega, f_rec_false]
      exact this
  | succ k ih =>
    obtain ⟨_, hb0, hb1, hc⟩ := ih
    have ha : ∀ w, f (w + 2*(k+1)) (2*(k+1)) true = (k+1+w).choose (k+1) := by
      intro w
      induction w with
      | zero =>
        rw [show 0 + 2*(k+1) = (2*k+1)+1 by omega, show 2*(k+1) = (2*k+1)+1 by omega,
          f_rec_true]
        rw [f_lt _ _ _ (by omega), Nat.zero_add]
        have := hb0 0
        rw [Nat.zero_add] at this
        rw [this]; simp
      | succ w ihw =>
        rw [show w + 1 + 2*(k+1) = (w + (2*k+1) + 1) + 1 by omega,
          show 2*(k+1) = (2*k+1)+1 by omega, f_rec_true]
        rw [show w + 2*(k+1) = w + (2*k+1) + 1 by omega, show 2*(k+1) = (2*k+1)+1 by omega] at ihw
        rw [ihw, show w + (2*k+1) + 1 = (w+1) + (2*k+1) by omega, hb0 (w+1)]
        rw [show k + 1 + (w+1) = (k + w + 1) + 1 by omega, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]; rw [show k + 1 + w = k + w + 1 by omega]; ring_nf
    have hb0' : ∀ w, f (w + (2*(k+1)+1)) (2*(k+1)+1) false = (k+1+w).choose (k+1) := by
      intro w
      rw [show w + (2*(k+1)+1) = (w + 2*(k+1)) + 1 by omega, f_rec_false, ha]
    have hb1' : ∀ w, f (w + (2*(k+1)+1)) (2*(k+1)+1) true = (k+1+w).choose (k+1) := by
      intro w
      induction w with
      | zero =>
        rw [show 0 + (2*(k+1)+1) = (2*(k+1)) + 1 by omega, f_rec_true, f_lt _ _ _ (by omega),
          Nat.zero_add]
        have := hc 0
        rw [Nat.zero_add, show 2*k+2 = 2*(k+1) by omega] at this
        rw [this]; simp
      | succ w ihw =>
        rw [show w + 1 + (2*(k+1)+1) = (w + (2*(k+1)+1)) + 1 by omega, f_rec_true, ihw]
        have := hc (w+1)
        rw [show w + 1 + (2*k+2) = w + (2*(k+1)+1) by omega, show 2*k+2 = 2*(k+1) by omega] at this
        rw [this, show k + 1 + (w+1) = (k + w + 1) + 1 by omega, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]; rw [show k + 1 + w = k + w + 1 by omega]; ring_nf
    refine ⟨ha, hb0', hb1', fun w => ?_⟩
    rw [show w + (2*(k+1)+2) = (w + (2*(k+1)+1)) + 1 by omega, show 2*(k+1)+2 = (2*(k+1)+1)+1 by omega,
      f_rec_false, hb1']

lemma f_total (n d : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    f n d true + f n d false =
      if Even d then (n - d / 2).choose (d / 2) + (n - d / 2 - 1).choose (d / 2 - 1)
      else 2 * (n - d / 2 - 1).choose (d / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, n = w + 2*(k+1) := ⟨n - 2*(k+1), by omega⟩
    have h1 := (f_closed (k+1)).1 w
    have h2 := (f_closed k).2.2.2 w
    rw [show 2*(k+1) = 2*k+2 by omega] at h1 ⊢
    rw [h1, h2, if_pos (by exact ⟨k+1, by omega⟩)]
    rw [show (2*k+2)/2 = k+1 by omega, show w + (2*k+2) - (k+1) = k+1+w by omega,
      show k+1+w-1 = k+w by omega, show k+1-1 = k by omega]
  · obtain ⟨w, rfl⟩ : ∃ w, n = w + (2*k+1) := ⟨n - (2*k+1), by omega⟩
    rw [(f_closed k).2.1 w, (f_closed k).2.2.1 w, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩)]
    rw [show (2*k+1)/2 = k by omega, show w + (2*k+1) - k - 1 = k+w by omega]
    ring


def goodSet (X T : Finset ℝ) (e : Bool) : Prop :=
  ∀ y ∈ X, y ∉ T → decide (Even (T.filter (fun x => y < x)).card) = e

lemma goodSet_insert_left {a : ℝ} {s T : Finset ℝ} {e : Bool} (h : ∀ x ∈ s, x < a)
    (hT : T ⊆ s) : goodSet (insert a s) T e ↔ (e = true ∧ goodSet s T e) := by
  have hemp : T.filter (fun x => a < x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx; exact not_lt.2 (h x (hT hx)).le
  constructor
  · intro H
    refine ⟨?_, fun y hy hyT => H y (mem_insert_of_mem hy) hyT⟩
    have := H a (mem_insert_self _ _) (fun h' => lt_irrefl a (h a (hT h')))
    rw [hemp] at this; simpa using this.symm
  · rintro ⟨rfl, H⟩ y hy hyT
    rcases mem_insert.1 hy with rfl | hy
    · rw [hemp]; simp
    · exact H y hy hyT

lemma goodSet_insert_both {a : ℝ} {s T : Finset ℝ} {e : Bool} (h : ∀ x ∈ s, x < a)
    (hT : T ⊆ s) : goodSet (insert a s) (insert a T) e ↔ goodSet s T (!e) := by
  have haT : a ∉ T := fun h' => lt_irrefl a (h a (hT h'))
  have key : ∀ y ∈ s, decide (Even ((insert a T).filter (fun x => y < x)).card) = e ↔
      decide (Even (T.filter (fun x => y < x)).card) = !e := by
    intro y hy
    rw [Finset.filter_insert, if_pos (h y hy), card_insert_of_notMem (fun h' => haT (mem_filter.1 h').1)]
    cases e <;> simp [Nat.even_add_one]
  constructor
  · intro H y hy hyT
    rw [← key y hy]
    exact H y (mem_insert_of_mem hy) (by
      rw [mem_insert]; push Not; exact ⟨(h y hy).ne, hyT⟩)
  · intro H y hy hyT
    rw [mem_insert] at hyT; push Not at hyT
    rcases mem_insert.1 hy with rfl | hy
    · exact absurd rfl hyT.1
    · rw [key y hy]; exact H y hy hyT.2

lemma goodSet_empty_T (X : Finset ℝ) (e : Bool) : goodSet X ∅ e ↔ (X = ∅ ∨ e = true) := by
  unfold goodSet
  constructor
  · intro H
    rcases X.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact Or.inl h
    · right; have := H y hy (by simp); simpa using this.symm
  · rintro (rfl | rfl) y hy _
    · simp at hy
    · simp

open scoped Classical in
noncomputable def A (X : Finset ℝ) (d : ℕ) (e : Bool) : ℕ :=
  ((X.powersetCard d).filter (fun T => goodSet X T e)).card

lemma A_eq (X : Finset ℝ) : ∀ d e, A X d e = f X.card d e := by
  classical
  induction X using Finset.induction_on_max with
  | empty =>
    intro d e
    cases d with
    | zero => simp [A, f, goodSet]
    | succ d => simp [A, f]
  | insert a s h ih =>
    intro d e
    have has : a ∉ s := fun h' => lt_irrefl a (h a h')
    rw [card_insert_of_notMem has]
    cases d with
    | zero =>
      have h1 : A (insert a s) 0 e = if e then 1 else 0 := by
        unfold A
        rw [powersetCard_zero]
        cases e <;> simp [filter_singleton, goodSet_empty_T]
      rw [h1]
      cases e
      · simp [f]
      · simp [f_zero_true]
    | succ d =>
      simp only [f]
      rw [← ih, ← ih]
      unfold A
      rw [powersetCard_succ_insert has, filter_union, card_union_of_disjoint]
      · congr 1
        · cases e
          · simp only [Bool.false_eq_true, ↓reduceIte, card_eq_zero, filter_eq_empty_iff]
            intro T hT hg
            have := (goodSet_insert_left h (mem_powersetCard.1 hT).1).1 hg
            simp at this
          · simp only [↓reduceIte]
            congr 1
            apply filter_congr
            intro T hT
            rw [goodSet_insert_left h (mem_powersetCard.1 hT).1]; simp
        · rw [filter_image, card_image_of_injOn]
          · congr 1
            apply filter_congr
            intro T hT
            exact goodSet_insert_both h (mem_powersetCard.1 hT).1
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : a ∉ T₁ := fun h' => has ((mem_powersetCard.1 (mem_filter.1 hT₁).1).1 h')
            have h2 : a ∉ T₂ := fun h' => has ((mem_powersetCard.1 (mem_filter.1 hT₂).1).1 h')
            have heq' : insert a T₁ = insert a T₂ := heq
            rw [← erase_insert h1, ← erase_insert h2, heq']
      · rw [disjoint_left]
        intro T hT hT'
        obtain ⟨U, _, rfl⟩ := mem_image.1 (mem_filter.1 hT').1
        exact has ((mem_powersetCard.1 (mem_filter.1 hT).1).1 (mem_insert_self _ _))

section Geo
open Polynomial OMA.S_mo_475234

def cf {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (k : Fin d) : ℝ := ℓ (fun j => if k = j then 1 else 0)

lemma ell_apply {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (y : Fin d → ℝ) :
    ℓ y = ∑ k, y k * cf ℓ k := by
  rw [LinearMap.pi_apply_eq_sum_univ ℓ y]; simp [cf, smul_eq_mul]

lemma ell_eq_zero_of_cf {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (h : ∀ k, cf ℓ k = 0) : ℓ = 0 := by
  ext y; simp [ell_apply ℓ, h]

noncomputable def polyOf {d : ℕ} (a : Fin d → ℝ) (c : ℝ) : ℝ[X] :=
  ∑ k : Fin d, C (a k) * X ^ (k.val + 1) - C c

lemma eval_polyOf {d : ℕ} (a : Fin d → ℝ) (c x : ℝ) :
    (polyOf a c).eval x = ∑ k : Fin d, a k * x ^ (k.val + 1) - c := by
  simp [polyOf, eval_finsetSum]

lemma ell_moment {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c x : ℝ) :
    ℓ (momentCurve d x) - c = (polyOf (cf ℓ) c).eval x := by
  rw [eval_polyOf, ell_apply]
  simp [momentCurve, mul_comm]

lemma coeff_polyOf {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (m : ℕ) :
    (polyOf a c).coeff (m + 1) = ∑ k : Fin d, if m = k.val then a k else 0 := by
  simp only [polyOf, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C]
  simp only [Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Nat.add_one_ne_zero,
    ↓reduceIte, sub_zero]

lemma coeff_polyOf_fin {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (k : Fin d) :
    (polyOf a c).coeff (k.val + 1) = a k := by
  rw [coeff_polyOf, Finset.sum_eq_single k]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h.symm)
  · simp

lemma polyOf_ne_zero {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (ha : a ≠ 0) : polyOf a c ≠ 0 := by
  intro h
  apply ha; funext k
  rw [← coeff_polyOf_fin a c k, h]; simp

lemma natDegree_polyOf_le {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (N : ℕ)
    (ha : ∀ k : Fin d, N ≤ k.val → a k = 0) : (polyOf a c).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_polyOf]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with h
  · exact ha k (by omega)
  · rfl

lemma exists_ell_of_poly {d : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∃ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∃ c : ℝ, (∀ x, ℓ (momentCurve d x) - c = p.eval x) ∧
      (∀ k : Fin d, cf ℓ k = p.coeff (k.val + 1)) := by
  refine ⟨∑ k : Fin d, p.coeff (k.val + 1) • LinearMap.proj k, - p.coeff 0, ?_, ?_⟩
  · intro x
    rw [eval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range]
    simp [momentCurve]
  · intro k
    simp [cf]

lemma card_roots_le {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (q : ℝ[X]) (hq : q ≠ 0)
    (N : ℕ) (hN : q.natDegree ≤ N) (S : Finset (Fin n)) (hS : ∀ i ∈ S, q.eval (t i) = 0) :
    S.card ≤ N := by
  by_contra hlt
  push Not at hlt
  apply hq
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (S.image t)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hS i hi
  · rw [Finset.card_image_of_injective _ ht]; omega

noncomputable def pT {n : ℕ} (t : Fin n → ℝ) (T : Finset (Fin n)) : ℝ[X] := ∏ i ∈ T, (X - C (t i))

lemma natDegree_pT {n : ℕ} (t : Fin n → ℝ) (T : Finset (Fin n)) : (pT t T).natDegree = T.card :=
  natDegree_finsetProd_X_sub_C_eq_card T t

lemma monic_pT {n : ℕ} (t : Fin n → ℝ) (T : Finset (Fin n)) : (pT t T).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma eval_pT {n : ℕ} (t : Fin n → ℝ) (T : Finset (Fin n)) (x : ℝ) :
    (pT t T).eval x = ∏ i ∈ T, (x - t i) := by
  simp [pT, eval_prod]

lemma eval_pT_eq_zero {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (T : Finset (Fin n))
    (j : Fin n) : (pT t T).eval (t j) = 0 ↔ j ∈ T := by
  rw [eval_pT, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h⟩; rw [sub_eq_zero] at h; rwa [ht h]
  · intro hj; exact ⟨j, hj, sub_self _⟩

lemma q_eq {n d : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (T : Finset (Fin n))
    (hT : T.card = d) (q : ℝ[X]) (hq : q.natDegree ≤ d) (hz : ∀ i ∈ T, q.eval (t i) = 0) :
    q = C (q.coeff d) * pT t T := by
  set r := q - C (q.coeff d) * pT t T with hr
  have hrdeg : r.natDegree ≤ d := by
    apply (natDegree_sub_le _ _).trans
    apply max_le hq
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pT, hT]
  have hrd : r.coeff d = 0 := by
    rw [hr, coeff_sub, coeff_C_mul, ← hT, ← natDegree_pT t T, (monic_pT t T).coeff_natDegree]
    simp
  have hrz : ∀ i ∈ T, r.eval (t i) = 0 := by
    intro i hi
    rw [hr, eval_sub, eval_mul, hz i hi, (eval_pT_eq_zero t ht T i).2 hi]; simp
  by_contra hne
  have hr0 : r ≠ 0 := by
    intro h0; apply hne; rw [← sub_eq_zero]; exact h0
  have hlt : r.natDegree < d := by
    rcases lt_or_eq_of_le hrdeg with h | h
    · exact h
    · exfalso; apply hr0; rw [← leadingCoeff_eq_zero, leadingCoeff, h, hrd]
  have := card_roots_le t ht r hr0 r.natDegree le_rfl T hrz
  omega

lemma prod_pos_iff {ι : Type*} [DecidableEq ι] (T : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ T, g i ≠ 0) :
    0 < ∏ i ∈ T, g i ↔ Even (T.filter (fun i => g i < 0)).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    have ih := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have ha := hg a (Finset.mem_insert_self _ _)
    have hP : ∏ i ∈ T, g i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert haT, Finset.filter_insert]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [if_pos hneg, Finset.card_insert_of_notMem (fun h => haT (Finset.mem_filter.1 h).1),
        Nat.even_add_one, ← ih, mul_pos_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · linarith
        · exact fun h => lt_irrefl _ (h.trans h2)
      · intro h
        right; exact ⟨hneg, lt_of_le_of_ne (not_lt.1 h) hP⟩
    · rw [if_neg (not_lt.2 hpos.le), ← ih]
      exact mul_pos_iff_of_pos_left hpos

lemma hull_le {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ x ∈ s, ℓ x ≤ c) : ∀ x ∈ convexHull ℝ s, ℓ x ≤ c := by
  intro x hx
  exact (convexHull_min h (convex_halfSpace_le ℓ.isLinear c)) hx

lemma face_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ x ∈ s, ℓ x ≤ c) :
    convexHull ℝ s ∩ {x | ℓ x = c} = convexHull ℝ (s ∩ {x | ℓ x = c}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxc⟩
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
    simp only [Set.mem_ofPred_eq, map_sum, map_smul, smul_eq_mul] at hxc
    have hsum : ∑ i, w i * (c - ℓ (z i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hxc, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hw0 i) (sub_nonneg.2 (h _ (hz i))))).1 hsum
    have hzero : ∀ i, ℓ (z i) ≠ c → w i = 0 := by
      intro i hi
      rcases mul_eq_zero.1 (hterm i (Finset.mem_univ _)) with h1 | h1
      · exact h1
      · exact absurd (sub_eq_zero.1 h1).symm hi
    set J := Finset.univ.filter (fun i => ℓ (z i) = c)
    have e1 : ∑ i ∈ J, w i = 1 := by
      rw [← hw1, Finset.sum_filter_of_ne]; intro i _ hi; by_contra hc; exact hi (hzero i hc)
    have e2 : ∑ i ∈ J, w i • z i = ∑ i, w i • z i := by
      rw [Finset.sum_filter_of_ne]; intro i _ hi; by_contra hc; exact hi (by rw [hzero i hc, zero_smul])
    rw [← e2]
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _; exact hw0 i
    · exact e1
    · intro i hi
      exact subset_convexHull ℝ _ ⟨hz i, (Finset.mem_filter.1 hi).2⟩
  · apply Set.subset_inter
    · exact convexHull_mono Set.inter_subset_left
    · exact convexHull_min Set.inter_subset_right (convex_hyperplane ℓ.isLinear c)

def Gale {n : ℕ} (t : Fin n → ℝ) (T : Finset (Fin n)) : Prop :=
  (∀ j ∉ T, 0 < (pT t T).eval (t j)) ∨ (∀ j ∉ T, (pT t T).eval (t j) < 0)

lemma cf_zero {d : ℕ} (k : Fin d) : cf (0 : (Fin d → ℝ) →ₗ[ℝ] ℝ) k = 0 := by simp [cf]

lemma gale_functional {d n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (hd : 1 ≤ d)
    (T : Finset (Fin n)) (hT : T.card = d) (hG : Gale t T) :
    ∃ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∃ c : ℝ, ℓ ≠ 0 ∧ (∀ j, ℓ (momentCurve d (t j)) ≤ c) ∧
      (∀ j, ℓ (momentCurve d (t j)) = c ↔ j ∈ T) := by
  obtain ⟨p, hpdeg, hpd, hple, hpz⟩ : ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.coeff d ≠ 0 ∧
      (∀ j, p.eval (t j) ≤ 0) ∧ (∀ j, p.eval (t j) = 0 ↔ j ∈ T) := by
    have hdeg : (pT t T).natDegree = d := by rw [natDegree_pT, hT]
    have hc : (pT t T).coeff d = 1 := by rw [← hdeg]; exact (monic_pT t T).coeff_natDegree
    rcases hG with hG | hG
    · refine ⟨-pT t T, by rw [natDegree_neg, hdeg], by rw [coeff_neg, hc]; norm_num, ?_, ?_⟩
      · intro j
        by_cases hj : j ∈ T
        · rw [eval_neg, (eval_pT_eq_zero t ht T j).2 hj]; simp
        · rw [eval_neg]; exact (neg_neg_of_pos (hG j hj)).le
      · intro j; rw [eval_neg, neg_eq_zero]; exact eval_pT_eq_zero t ht T j
    · refine ⟨pT t T, hdeg.le, by rw [hc]; norm_num, ?_, eval_pT_eq_zero t ht T⟩
      intro j
      by_cases hj : j ∈ T
      · rw [(eval_pT_eq_zero t ht T j).2 hj]
      · exact (hG j hj).le
  obtain ⟨ℓ, c, hev, hcf⟩ := exists_ell_of_poly p hpdeg
  refine ⟨ℓ, c, ?_, ?_, ?_⟩
  · intro h0
    have := hcf ⟨d-1, by omega⟩
    rw [h0, cf_zero, show d - 1 + 1 = d by omega] at this
    exact hpd this.symm
  · intro j; have := hev (t j); have := hple j; linarith
  · intro j; rw [← hpz j, ← hev (t j), sub_eq_zero]

lemma face_range {d n : ℕ} (v : Fin n → (Fin d → ℝ)) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ j, ℓ (v j) ≤ c) :
    convexHull ℝ (Set.range v) ∩ {x | ℓ x = c} = convexHull ℝ (v '' {j | ℓ (v j) = c}) := by
  rw [face_eq (Set.range v) ℓ c (by rintro _ ⟨j, rfl⟩; exact h j)]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, hy⟩

lemma vectorSpan_hull {d : ℕ} (s : Set (Fin d → ℝ)) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

lemma facet_of_gale {d n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (hd : 1 ≤ d)
    (T : Finset (Fin n)) (hT : T.card = d) (hG : Gale t T) :
    IsFacet d (cyclicPolytope d n t) (convexHull ℝ ((fun i => momentCurve d (t i)) '' T)) := by
  classical
  set v := fun i => momentCurve d (t i) with hv
  obtain ⟨ℓ, c, hℓ, hle, hiff⟩ := gale_functional t ht hd T hT hG
  have hF : cyclicPolytope d n t ∩ {x | ℓ x = c} = convexHull ℝ (v '' T) := by
    unfold cyclicPolytope
    rw [face_range v ℓ c hle]
    congr 2
    ext j; exact hiff j
  have hTne : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hTne
  refine ⟨⟨ℓ, c, hℓ, ?_, hF.symm⟩, ⟨v i0, subset_convexHull ℝ _ ⟨i0, hi0, rfl⟩⟩, ?_⟩
  · unfold cyclicPolytope
    exact hull_le _ ℓ c (by rintro _ ⟨j, rfl⟩; exact hle j)
  rw [vectorSpan_hull]
  have hdim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  apply le_antisymm
  · have hker : vectorSpan ℝ (v '' T) ≤ LinearMap.ker ℓ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, ⟨i, hi, rfl⟩, y, ⟨j, hj, rfl⟩, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
      rw [(hiff i).2 hi, (hiff j).2 hj, sub_self]
    have h1 := Submodule.finrank_mono hker
    have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero hℓ
    omega
  · by_contra hlt
    push Not at hlt
    set W := vectorSpan ℝ (v '' T)
    set e : Fin d → ℝ := fun j => if (⟨d-1, by omega⟩ : Fin d) = j then 1 else 0
    have hW' : Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {e}) < d := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span ℝ {e})
      have h2 : Module.finrank ℝ ↥(Submodule.span ℝ {e}) ≤ 1 := by
        have := finrank_span_le_card (R := ℝ) ({e} : Set (Fin d → ℝ))
        simpa using this
      omega
    have hlt' : W ⊔ Submodule.span ℝ {e} < ⊤ := by
      apply lt_top_iff_ne_top.2
      intro htop
      rw [htop, finrank_top, hdim] at hW'
      omega
    obtain ⟨ℓ', hℓ'0, hℓ'⟩ := Submodule.exists_le_ker_of_lt_top _ hlt'
    have hcf0 : cf ℓ' ⟨d-1, by omega⟩ = 0 := by
      have : e ∈ LinearMap.ker ℓ' := hℓ' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
      exact this
    set q := polyOf (cf ℓ') (ℓ' (v i0))
    have hq0 : q ≠ 0 := by
      apply polyOf_ne_zero
      intro h; apply hℓ'0; apply ell_eq_zero_of_cf; intro k; rw [h]; rfl
    have hqdeg : q.natDegree ≤ d - 1 := by
      apply natDegree_polyOf_le
      intro k hk
      have : k = ⟨d-1, by omega⟩ := Fin.ext (by have := k.isLt; simp; omega)
      rw [this, hcf0]
    have hqz : ∀ i ∈ T, q.eval (t i) = 0 := by
      intro i hi
      rw [← ell_moment]
      have hmem : v i -ᵥ v i0 ∈ W := vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨i0, hi0, rfl⟩
      have : v i -ᵥ v i0 ∈ LinearMap.ker ℓ' := hℓ' (Submodule.mem_sup_left hmem)
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      rw [sub_eq_zero]; exact this
    have := card_roots_le t ht q hq0 (d-1) hqdeg T hqz
    omega

lemma mem_of_gale {d n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (hd : 1 ≤ d)
    (T : Finset (Fin n)) (hT : T.card = d) (hG : Gale t T) (j : Fin n) :
    momentCurve d (t j) ∈ convexHull ℝ ((fun i => momentCurve d (t i)) '' T) ↔ j ∈ T := by
  constructor
  · intro hj
    obtain ⟨ℓ, c, _, hle, hiff⟩ := gale_functional t ht hd T hT hG
    have hsub : convexHull ℝ ((fun i => momentCurve d (t i)) '' T) ⊆ {x | ℓ x = c} := by
      apply convexHull_min _ (convex_hyperplane ℓ.isLinear c)
      rintro _ ⟨i, hi, rfl⟩; exact (hiff i).2 hi
    exact (hiff j).1 (hsub hj)
  · intro hj; exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩

lemma gale_of_facet {d n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (hd : 1 ≤ d)
    (F : Set (Fin d → ℝ)) (hF : IsFacet d (cyclicPolytope d n t) F) :
    ∃ T : Finset (Fin n), T.card = d ∧ Gale t T ∧
      F = convexHull ℝ ((fun i => momentCurve d (t i)) '' T) := by
  classical
  obtain ⟨⟨ℓ, c, hℓ, hP, hFeq⟩, hne, hrank⟩ := hF
  set v := fun i => momentCurve d (t i) with hv
  set T := Finset.univ.filter (fun i => ℓ (v i) = c) with hTdef
  have hle : ∀ j, ℓ (v j) ≤ c := fun j => hP _ (subset_convexHull ℝ _ ⟨j, rfl⟩)
  have hFT : F = convexHull ℝ (v '' T) := by
    rw [hFeq]; unfold cyclicPolytope
    rw [face_range v ℓ c hle]
    congr 2; ext j; simp [T]
  set q := polyOf (cf ℓ) c
  have hq0 : q ≠ 0 := by
    apply polyOf_ne_zero
    intro h; apply hℓ; apply ell_eq_zero_of_cf; intro k; rw [h]; rfl
  have hqdeg : q.natDegree ≤ d := natDegree_polyOf_le _ _ d (fun k hk => absurd k.isLt (by omega))
  have hqev : ∀ i, q.eval (t i) = ℓ (v i) - c := fun i => (ell_moment ℓ c (t i)).symm
  have hqz : ∀ i ∈ T, q.eval (t i) = 0 := by
    intro i hi; rw [hqev, (Finset.mem_filter.1 hi).2, sub_self]
  have hTle := card_roots_le t ht q hq0 d hqdeg T hqz
  have hTge : d ≤ T.card := by
    obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := by
      rcases Nat.eq_zero_or_pos T.card with h | h
      · exfalso
        rw [Finset.card_eq_zero] at h
        rw [hFT, h] at hne
        simp at hne
      · exact ⟨T.card - 1, by omega⟩
    have h1 := finrank_vectorSpan_image_finset_le (k := ℝ) v T hm
    rw [hFT, vectorSpan_hull, ← Finset.coe_image] at hrank
    omega
  have hTd : T.card = d := le_antisymm hTle hTge
  refine ⟨T, hTd, ?_, hFT⟩
  have hqe := q_eq t ht T hTd q hqdeg hqz
  set a := q.coeff d
  have ha : a ≠ 0 := by intro h; apply hq0; rw [hqe, h]; simp
  have hneg : ∀ j ∉ T, a * (pT t T).eval (t j) < 0 := by
    intro j hj
    have h1 : q.eval (t j) < 0 := by
      rw [hqev]
      have : ℓ (v j) ≠ c := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have := hle j
      exact sub_neg.2 (lt_of_le_of_ne this ‹_›)
    rw [hqe, eval_mul, eval_C] at h1
    exact h1
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · left; intro j hj
    by_contra h; push Not at h
    have := hneg j hj
    nlinarith
  · right; intro j hj
    by_contra h; push Not at h
    have := hneg j hj
    nlinarith

lemma pos_iff_even {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (T : Finset (Fin n))
    (j : Fin n) (hj : j ∉ T) :
    0 < (pT t T).eval (t j) ↔ Even (T.filter (fun i => t j < t i)).card := by
  classical
  rw [eval_pT, prod_pos_iff T (fun i => t j - t i)]
  · rw [Finset.filter_congr (fun i _ => sub_neg (a := t j) (b := t i))]
  · intro i hi h
    rw [sub_eq_zero] at h
    exact hj (ht h ▸ hi)

lemma goodSet_map_iff {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (T : Finset (Fin n))
    (e : Bool) :
    goodSet (Finset.univ.map ⟨t, ht⟩) (T.map ⟨t, ht⟩) e ↔
      ∀ j ∉ T, decide (Even (T.filter (fun i => t j < t i)).card) = e := by
  classical
  have hc : ∀ j, ((T.map ⟨t, ht⟩).filter (fun x => t j < x)).card =
      (T.filter (fun i => t j < t i)).card := by
    intro j; rw [Finset.filter_map, Finset.card_map]; rfl
  constructor
  · intro H j hj
    rw [← hc]
    apply H (t j) (Finset.mem_map_of_mem _ (Finset.mem_univ j))
    intro h
    exact hj ((Finset.mem_map' ⟨t, ht⟩).1 h)
  · intro H y hy hyT
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hy
    have hj : j ∉ T := fun h => hyT (Finset.mem_map_of_mem _ h)
    have := H j hj
    rw [← hc] at this
    exact this

lemma gale_iff {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) (T : Finset (Fin n)) :
    Gale t T ↔ goodSet (Finset.univ.map ⟨t, ht⟩) (T.map ⟨t, ht⟩) true ∨
      goodSet (Finset.univ.map ⟨t, ht⟩) (T.map ⟨t, ht⟩) false := by
  rw [goodSet_map_iff, goodSet_map_iff, Gale]
  apply or_congr
  · apply forall_congr'; intro j; apply forall_congr'; intro hj
    rw [pos_iff_even t ht T j hj]; simp
  · apply forall_congr'; intro j; apply forall_congr'; intro hj
    have hne : (pT t T).eval (t j) ≠ 0 := fun h => hj ((eval_pT_eq_zero t ht T j).1 h)
    rw [← not_le, le_iff_lt_or_eq, or_iff_left (Ne.symm hne), pos_iff_even t ht T j hj]
    simp

end Geo

end OMA.Aux

open OMA.Aux OMA.S_mo_475234 in
theorem OMA.solution : type_of% @OMA.S_mo_475234.main := by
  intro d n t hd hn ht
  classical
  set v := fun i => momentCurve d (t i) with hv
  set G := (Finset.univ.powersetCard d).filter (Gale t) with hGdef
  have hS : {F | IsFacet d (cyclicPolytope d n t) F} =
      (fun T : Finset (Fin n) => convexHull ℝ (v '' ↑T)) '' (G : Set (Finset (Fin n))) := by
    ext F
    constructor
    · intro hF
      obtain ⟨T, hT, hG, rfl⟩ := gale_of_facet t ht hd F hF
      exact ⟨T, by simp [G, hT, hG], rfl⟩
    · rintro ⟨T, hTG, rfl⟩
      simp only [G, Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hTG
      exact facet_of_gale t ht hd T hTG.1.2 hTG.2
  rw [hS, Set.ncard_image_of_injOn, Set.ncard_coe_finset]
  · have hA : ∀ e, A (Finset.univ.map ⟨t, ht⟩) d e =
        ((Finset.univ.powersetCard d).filter
          (fun T => goodSet (Finset.univ.map ⟨t, ht⟩) (T.map ⟨t, ht⟩) e)).card := by
      intro e
      unfold A
      rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
      congr 1
    have hX : (Finset.univ.map (⟨t, ht⟩ : Fin n ↪ ℝ)).card = n := by simp
    have h1 : ∀ e, f n d e = A (Finset.univ.map ⟨t, ht⟩) d e := fun e => by rw [A_eq, hX]
    rw [← f_total n d hd hn, h1, h1, hA, hA, hGdef,
      Finset.filter_congr (fun T _ => gale_iff t ht T), Finset.filter_or,
      Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro T hT h1 h2
    rw [goodSet_map_iff] at h1 h2
    have hTc := (Finset.mem_powersetCard.1 hT).2
    obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
      by_contra hall
      push Not at hall
      have : T = Finset.univ := Finset.eq_univ_iff_forall.2 hall
      rw [this, Finset.card_univ, Fintype.card_fin] at hTc
      omega
    have := (h1 j hj).symm.trans (h2 j hj)
    simp at this
  · intro T1 h1 T2 h2 heq
    simp only [G, Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at h1 h2
    ext j
    rw [← mem_of_gale t ht hd T1 h1.1.2 h1.2 j, ← mem_of_gale t ht hd T2 h2.1.2 h2.2 j]
    simp only [v] at heq
    rw [heq]
