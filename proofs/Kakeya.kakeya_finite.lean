import FormalConjectures.Wikipedia.Kakeya

namespace KK
noncomputable section
open Polynomial Finset
open scoped Classical

theorem uniZ {F : Type*} [Field F] [Fintype F] {f : Polynomial F} {r : ℕ}
    (hd : f.natDegree < Fintype.card F * r) (hz : ∀ t : F, ∀ j < r, (f.comp (C t + X)).coeff j = 0) : f = 0 := by
  by_contra hf
  have h (t : F) : r ≤ f.roots.count t := by
    rw [count_roots, rootMultiplicity_eq_natTrailingDegree]
    exact le_natTrailingDegree (mt comp_X_add_C_eq_zero_iff.mp hf) (by simpa only [add_comm X (C t)] using hz t)
  have hs := sum_le_sum (s := univ) fun t _ ↦ h t
  rw [Multiset.sum_count_eq_card fun _ _ ↦ mem_univ _] at hs
  simp only [sum_const, card_univ, smul_eq_mul] at hs
  exact hd.not_ge (hs.trans f.card_roots')

theorem bCof {F : Type*} [CommSemiring F] (t : F) (k j : ℕ) : ((C t + X) ^ k).coeff j = (k.choose j : F) * t ^ (k - j) := by
  rw [add_comm, coeff_X_add_C_pow, mul_comm]

def jF {F : Type*} [Field F] (a i : ℕ) (p b : F) : Polynomial F := C (a.choose i : F) * (C p + C b * X) ^ (a - i)
def tF {F : Type*} [Field F] (a e : ℕ) (p : F) : F := (a.choose e : F) * p ^ (a - e)

theorem jFExp {F : Type*} [Field F] {a B : ℕ} (ha : a < B) (i : ℕ) (p b : F) :
    jF a i p b = ∑ e : Fin B, C (tF a e p) * jF e i 0 b := by
  let v : Polynomial F := C b * X; let f : Polynomial (Polynomial F) := (C (C p) + X) ^ a
  have hdeg : f.natDegree ≤ a :=
    (natDegree_pow_le_of_le a (p := C (C p) + X) (m := 1) (natDegree_add_le_of_degree_le (by simp) (by simp))).trans (by simp)
  have h := congrArg (fun u : Polynomial (Polynomial F) ↦ (u.comp (C v + X)).coeff i) (f.as_sum_range_C_mul_X_pow' (hdeg.trans_lt ha))
  rw [show f.comp (C v + X) = (C (C p + v) + X) ^ a by simp [f, pow_comp, add_comp, add_assoc], bCof, Polynomial.sum_comp, finsetSum_coeff] at h
  simp only [C_mul_comp, X_pow_comp, coeff_C_mul, bCof, f] at h
  rw [Fin.sum_univ_eq_sum_range fun e : ℕ ↦ C (tF a e p) * jF e i 0 b]
  simpa only [v, jF, tF, map_mul, map_pow, _root_.map_natCast, map_zero, zero_add, mul_assoc] using h

def wt {n : ℕ} (a : Fin n → ℕ) := ∑ k, a k
def tm {F : Type*} [Field F] {n : ℕ} (a i : Fin n → ℕ) (p b : Fin n → F) := ∏ k, jF (a k) (i k) (p k) (b k)
def sym {F : Type*} [Field F] {n : ℕ} (a i : Fin n → ℕ) (b : Fin n → F) := ∏ k, tF (a k) (i k) (b k)

theorem badF {F : Type*} [Field F] {n : ℕ} {a i : Fin n → ℕ} (h : ¬ i ≤ a) (p b : Fin n → F) : tm a i p b = 0 ∧ sym a i b = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, a k < i k := by simpa only [Pi.le_def, not_forall, not_le] using h
  exact ⟨prod_eq_zero (mem_univ k) (by simp [jF, Nat.choose_eq_zero_of_lt hk]),
    prod_eq_zero (mem_univ k) (by simp [tF, Nat.choose_eq_zero_of_lt hk])⟩

theorem fDeg {F : Type*} [Field F] (a i : ℕ) (p b : F) : (jF a i p b).natDegree ≤ a - i :=
  (natDegree_C_mul_le _ _).trans <| natDegree_pow_le.trans <| by
    have H : (C p + C b * X).natDegree ≤ 1 := (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    simpa using Nat.mul_le_mul_left (a - i) H

theorem fTop {F : Type*} [Field F] (a i : ℕ) (p b : F) : (jF a i p b).coeff (a - i) = tF a i b := by
  have H : (C p + C b * X).natDegree ≤ 1 := (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  simp only [jF, tF, coeff_C_mul]; congr 1; simpa using coeff_pow_of_natDegree_le (m := a - i) H

theorem topP {F : Type*} [Field F] {α : Type*} (s : Finset α) (f : α → Polynomial F) (v : α → ℕ) (hf : ∀ k ∈ s, (f k).natDegree ≤ v k) :
    (∏ k ∈ s, f k).coeff (∑ k ∈ s, v k) = ∏ k ∈ s, (f k).coeff (v k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [prod_insert hk, sum_insert hk]
    rw [coeff_mul_add_eq_of_natDegree_le (hf k (by simp)) ((natDegree_prod_le ..).trans (sum_le_sum fun l hl ↦ hf l (by simp [hl]))),
      ih fun l hl ↦ hf l (by simp [hl])]

theorem tmTop {F : Type*} [Field F] {n : ℕ} {a i : Fin n → ℕ} (p b : Fin n → F) (j : ℕ) (h : wt a ≤ wt i + j) :
    (tm a i p b).coeff j = if wt a = wt i + j then sym a i b else 0 := by
  by_cases H : i ≤ a
  · have he : (∑ k, (a k - i k)) + wt i = wt a := by
      simp only [wt, ← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (H k)
    by_cases heq : wt a = wt i + j
    · rw [if_pos heq, show j = ∑ k, (a k - i k) by omega]; unfold tm sym
      rw [topP _ _ _ fun k _ ↦ fDeg ..]; exact prod_congr rfl fun k _ ↦ fTop ..
    · rw [if_neg heq]; exact coeff_eq_zero_of_natDegree_lt
        (((natDegree_prod_le ..).trans (sum_le_sum fun k _ ↦ fDeg ..)).trans_lt (by omega))
  · rcases badF H p b with ⟨h₁, h₂⟩; simp [h₁, h₂]

theorem tmOrg {F : Type*} [Field F] {n : ℕ} (a i : Fin n → ℕ) (b : Fin n → F) (j : ℕ) (hj : wt a ≠ wt i + j) :
    (tm a i 0 b).coeff j = 0 := by
  by_cases H : i ≤ a
  · have he : (∑ k, (a k - i k)) + wt i = wt a := by
      simp only [wt, ← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (H k)
    have hv : tm a i 0 b = C (sym a i b) * X ^ (∑ k, (a k - i k)) := by
      unfold tm sym
      simp only [jF, Pi.zero_apply, C_0, zero_add, mul_pow, ← mul_assoc, prod_mul_distrib, ← map_pow, ← map_mul, ← map_prod, tF, prod_pow_eq_pow_sum]
    rw [hv, C_mul_X_pow_eq_monomial, coeff_monomial, if_neg (by omega)]
  · simp [(badF H (0 : Fin n → F) b).1]

theorem tmSh {F : Type*} [Field F] {n : ℕ} (a i : Fin n → ℕ) (p b : Fin n → F) (t : F) :
    (tm a i p b).comp (C t + X) = tm a i (p + t • b) b := by
  simp only [tm, jF, Polynomial.prod_comp, mul_comp, C_comp, pow_comp, add_comp, X_comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  exact prod_congr rfl fun k _ ↦ by rw [show C (p k) + C (b k) * (C t + X) = C (p k) + C t * C (b k) + C (b k) * X by ring]

def jt {F : Type*} [Field F] {n : ℕ} {A : Type*} [Fintype A] (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ) (p b : Fin n → F) :=
  ∑ u, C (c u) * tm (a u) i p b
def lCof {F : Type*} [Field F] {n : ℕ} {A : Type*} [Fintype A] (a : A → Fin n → ℕ) (c : A → F) (e : Fin n → ℕ) (p : Fin n → F) :=
  ∑ u, c u * sym (a u) e p

theorem loJt {F : Type*} [Field F] {n : ℕ} {A : Type*} [Fintype A] {B : ℕ} (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ)
    (p b : Fin n → F) (j : ℕ) (ha : ∀ u k, a u k < B) (hz : ∀ e : Fin n → ℕ, wt e = wt i + j → lCof a c e p = 0) :
    (jt a c i p b).coeff j = 0 := by
  have tmExp (u : A) : tm (a u) i p b = ∑ e : Fin n → Fin B, C (sym (a u) (fun k ↦ e k) p) * tm (fun k ↦ e k) i 0 b := by
    unfold tm; conv_lhs => enter [2, k]; rw [jFExp (ha u k)]
    rw [Fintype.prod_sum]; exact sum_congr rfl fun e _ ↦ by simp only [prod_mul_distrib, ← map_prod, sym, Pi.zero_apply]
  have hex : jt a c i p b = ∑ e : Fin n → Fin B, C (lCof a c (fun k ↦ e k) p) * tm (fun k ↦ e k) i 0 b := by
    unfold jt lCof; simp_rw [tmExp, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun e _ ↦ by simp only [map_sum, sum_mul, map_mul, mul_assoc]
  rw [hex, finsetSum_coeff]
  refine sum_eq_zero fun e _ ↦ ?_; rw [coeff_C_mul]
  by_cases h : wt (fun k ↦ (e k : ℕ)) = wt i + j
  · rw [hz _ h, zero_mul]
  · rw [tmOrg _ _ _ _ h, mul_zero]

theorem jtCf {F : Type*} [Field F] {n : ℕ} {A : Type*} [Fintype A] (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ)
    (p b : Fin n → F) (j : ℕ) : (jt a c i p b).coeff j = ∑ u, c u * (tm (a u) i p b).coeff j := by
  simp only [jt, finsetSum_coeff, coeff_C_mul]

theorem lnZ {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : Type*} [Fintype A] {B : ℕ} (a : A → Fin n → ℕ) (c : A → F)
    (i : Fin n → ℕ) (p b : Fin n → F) (hB : ∀ u, wt (a u) < Fintype.card F * B)
    (hz : ∀ (t : F) (j : ℕ), Fintype.card F * j + wt i < Fintype.card F * B → (jt a c i (p + t • b) b).coeff j = 0) :
    jt a c i p b = 0 := by
  let q := Fintype.card F; have hq : 0 < q := Fintype.card_pos; by_contra hn
  let g := jt a c i p b; let D := g.natDegree
  have hD : q * B > wt i + D := by
    by_contra! h
    have hzD : g.coeff D = 0 := by
      rw [show g = jt a c i p b from rfl, jtCf]
      exact sum_eq_zero fun u _ ↦ by
        have hl : wt (a u) < wt i + D := (hB u).trans_le h
        rw [tmTop _ _ _ hl.le, if_neg hl.ne, mul_zero]
    exact (leadingCoeff_ne_zero.mpr hn) (by simpa [D, coeff_natDegree] using hzD)
  let s := wt i; let R := B - s / q
  have hdv : s / q < B := (Nat.div_lt_iff_lt_mul hq).2 (by rw [mul_comm]; change wt i < q * B; omega)
  have hlw := Nat.mul_div_le s q
  have hsm : q * R + q * (s / q) = q * B := by rw [← Nat.mul_add]; congr 1; exact Nat.sub_add_cancel hdv.le
  have hd : D < q * R := by change s + D < q * B at hD; omega
  apply hn; apply uniZ hd; intro t j hj
  rw [show (jt a c i p b).comp (C t + X) = jt a c i (p + t • b) b by simp only [jt, Polynomial.sum_comp, mul_comp, C_comp, tmSh]]
  apply hz
  have hh := (Nat.div_lt_iff_lt_mul hq).1 (by rw [Nat.add_mul_div_right _ _ hq, add_comm]; exact (by dsimp [R] at hj; omega : j + s / q < B))
  change q * j + s < q * B; simpa [mul_comm, add_comm] using hh

theorem gAux {F : Type*} [Field F] [Fintype F] {ι : Type*} (d : ℕ) (s : Finset ι) (e : ι → Fin d → ℕ) (c : ι → F)
    (hc : ∀ x ∈ s, c x ≠ 0) (hne : s.Nonempty) (hin : Set.InjOn e s) (r : ℕ) (hd : ∀ x ∈ s, (∑ k, e x k) < Fintype.card F * r)
    (hz : ∀ (b : Fin d → F) (i : Fin d → ℕ), (∑ k, i k) < r →
      ∑ x ∈ s, c x * (∏ k, ((e x k).choose (i k) : F) * b k ^ (e x k - i k)) = 0) : False := by
  induction d generalizing s r with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    have hr : 0 < r := by by_contra! h; simpa [show r = 0 by omega] using hd x hx
    have h := hz 0 0 (by simpa)
    simp only [univ_eq_empty, prod_empty, mul_one] at h
    rw [sum_eq_single_of_mem x hx] at h
    · exact hc x hx h
    · exact fun y hy hyx ↦ (hyx (hin hy hx (Subsingleton.elim _ _))).elim
  | succ d ih =>
    let D := s.sup fun x ↦ e x 0; let q := Fintype.card F; have hq : 0 < q := Fintype.card_pos
    obtain ⟨z, hzm, hDz⟩ := exists_mem_eq_sup s hne fun x ↦ e x 0
    have htp : e z 0 = D := hDz.symm
    have hmx (x) (hx : x ∈ s) : e x 0 ≤ D := le_sup (f := fun x ↦ e x 0) hx
    let S := s.filter fun x ↦ e x 0 = D; have hS : S.Nonempty := ⟨z, mem_filter.mpr ⟨hzm, htp⟩⟩
    let m := D / q; have hmD : q * m ≤ D := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have hDlt := Nat.lt_mul_div_succ D hq
    have hmr : m < r := by
      have h := hd z hzm; rw [Fin.sum_univ_succ, htp] at h
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; change D < Fintype.card F * r; omega)
    refine ih S (fun x k ↦ e x k.succ) (fun x hx ↦ hc x (mem_filter.mp hx).1) hS (r := r - m)
      (fun x hx y hy h ↦ hin (mem_filter.mp hx).1 (mem_filter.mp hy).1
        (funext (Fin.cases ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (congrFun h))))
      (fun x hx ↦ by
        obtain ⟨hxs, hxD⟩ := mem_filter.mp hx; have h := hd x hxs
        rw [Fin.sum_univ_succ, hxD] at h; change _ < q * (r - m); rw [Nat.mul_sub_left_distrib]
        change D + _ < q * r at h; omega)
      fun b i hi ↦ ?_
    let w (x : ι) : F := c x * ∏ k, ((e x k.succ).choose (i k) : F) * b k ^ (e x k.succ - i k)
    let f : Polynomial F := ∑ x ∈ s, monomial (e x 0) (w x)
    have hf : f = 0 := uniZ (r := m + 1)
      (lt_of_le_of_lt (natDegree_sum_le_of_forall_le s _ fun x hx ↦ (natDegree_monomial_le _).trans (hmx x hx)) hDlt)
      fun t j hj ↦ by
        have hij : (∑ k, (Fin.cons j i) k) < r := by rw [Fin.sum_univ_succ]; simpa using (show j + ∑ k, i k < r by omega)
        have v := hz (Fin.cons t b) (Fin.cons j i) hij
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at v
        dsimp [f]; rw [Polynomial.sum_comp, finsetSum_coeff]
        convert v using 1
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, C_mul_comp, X_pow_comp, coeff_C_mul, bCof]; dsimp [w]; ring
    have hcf := congrArg (fun g : Polynomial F ↦ g.coeff D) hf
    change (∑ x ∈ s, monomial (e x 0) (w x)).coeff D = (0 : Polynomial F).coeff D at hcf
    simpa only [S, sum_filter, finsetSum_coeff, coeff_monomial, coeff_zero, w] using hcf

theorem gVan {F : Type*} [Field F] [Fintype F] {ι : Type*} {d r : ℕ} (s : Finset ι) (e : ι → Fin d → ℕ) (c : ι → F)
    (hin : Set.InjOn e s) (hd : ∀ x ∈ s, (∑ k, e x k) < Fintype.card F * r)
    (hz : ∀ (b : Fin d → F) (i : Fin d → ℕ), (∑ k, i k) < r →
      ∑ x ∈ s, c x * (∏ k, ((e x k).choose (i k) : F) * b k ^ (e x k - i k)) = 0) : ∀ x ∈ s, c x = 0 := fun x hx ↦ by
  by_contra hcx; let S := s.filter fun y ↦ c y ≠ 0
  refine gAux d S e c (fun _ hy ↦ (mem_filter.mp hy).2) ⟨x, mem_filter.mpr ⟨hx, hcx⟩⟩
    (hin.mono (filter_subset _ _)) r (fun _ hy ↦ hd _ (mem_filter.mp hy).1) fun b i hi ↦ ?_
  rw [← hz b i hi]; exact sum_subset (filter_subset _ _) fun y hys hy ↦ by
    have hcy : c y = 0 := by simpa [S, hys] using hy
    rw [hcy, zero_mul]

def pws {d : ℕ} (u : (Fin d → ℕ) × ℕ) : Fin (d + 1) → ℕ := Fin.cons u.2 u.1
def dr {F : Type*} [One F] {d : ℕ} (b : Fin d → F) : Fin (d + 1) → F := Fin.cons 1 b
def ord {d : ℕ} (i : Fin d → ℕ) : Fin (d + 1) → ℕ := Fin.cons 0 i
lemma wtP {d : ℕ} (u : (Fin d → ℕ) × ℕ) : wt (pws u) = wt u.1 + u.2 := by simp [wt, pws, Fin.sum_univ_succ, add_comm]
lemma wtO {d : ℕ} (i : Fin d → ℕ) : wt (ord i) = wt i := by simp [wt, ord, Fin.sum_univ_succ]
lemma symD {F : Type*} [Field F] {d : ℕ} (u : (Fin d → ℕ) × ℕ) (i : Fin d → ℕ) (b : Fin d → F) :
    sym (pws u) (ord i) (dr b) = ∏ k, ((u.1 k).choose (i k) : F) * b k ^ (u.1 k - i k) := by
  simp [sym, pws, ord, dr, tF, Fin.prod_univ_succ]

theorem rec {F : Type*} [Field F] [Fintype F] {d r : ℕ} {A : Type*} [Fintype A] (a : A → (Fin d → ℕ) × ℕ)
    (ha : Function.Injective a) (hdeg : ∀ u, wt (a u).1 < Fintype.card F * r) (c : A → F)
    (base : (Fin d → F) → Fin (d + 1) → F)
    (hz : ∀ (b : Fin d → F) (i : Fin d → ℕ), wt i < r → jt (fun u ↦ pws (a u)) c (ord i) (base b) (dr b) = 0) :
    c = 0 := by
  by_contra hc
  let deg (u : A) := wt (pws (a u)); let S := univ.filter fun u ↦ c u ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨u, hu⟩ : ∃ u, c u ≠ 0 := by simpa [funext_iff] using hc
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  obtain ⟨u₀, hu₀, hmx⟩ := S.exists_max_image deg hS
  let D := deg u₀; let T := univ.filter fun u ↦ deg u = D
  have hin : Set.InjOn (fun u ↦ (a u).1) T := fun x hx y hy he ↦ by
    change (a x).1 = (a y).1 at he; refine ha (Prod.ext he ?_)
    have h₁ := (mem_filter.mp hx).2; have h₂ := (mem_filter.mp hy).2; dsimp [deg] at h₁ h₂
    rw [wtP, he] at h₁; rw [wtP] at h₂; omega
  refine (mem_filter.mp hu₀).2 (gVan T (fun u ↦ (a u).1) c hin (fun u _ ↦ hdeg u) (fun b i hi ↦ ?_) u₀ (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  change wt i < r at hi; simp_rw [← symD]
  by_cases hsm : wt i ≤ D
  · let j := D - wt i; have hj : wt (ord i) + j = D := by rw [wtO]; dsimp [j]; omega
    have h := congrArg (fun g : Polynomial F ↦ g.coeff j) (hz b i hi); simp only [jtCf, coeff_zero] at h
    rw [← h, sum_filter]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hcu : c u = 0
    · simp [hcu]
    · have hdu : deg u ≤ D := hmx u (mem_filter.mpr ⟨mem_univ _, hcu⟩)
      rw [tmTop _ _ _ (hj ▸ hdu), hj]; change (if deg u = D then _ else _) = _ * (if deg u = D then _ else _)
      split_ifs <;> simp
  · refine sum_eq_zero fun u hu ↦ ?_
    have hh := (mem_filter.mp hu).2
    have hbad : ¬ ord i ≤ pws (a u) := fun he ↦ hsm (by have hle : wt (ord i) ≤ deg u := sum_le_sum fun k _ ↦ he k; rwa [wtO, hh] at hle)
    rw [(badF hbad (base b) (dr b)).2, mul_zero]

abbrev AA (d q m : ℕ) := {a : (Fin d → ℕ) × ℕ // wt a.1 + a.2 < ((2 * q - 1) * m) * q ∧ wt a.1 < (m * q) * q}
abbrev Lo (d q m : ℕ) := {a : (Fin d → ℕ) × ℕ // wt a.1 + a.2 < (2 * q - 1) * m}
abbrev Hi (d q m : ℕ) := {a : (Fin d → ℕ) × ℕ // wt a.1 < m * q ∧ (2 * q - 1) * m ≤ wt a.1 + a.2 ∧ q * a.2 + wt a.1 < q * ((2 * q - 1) * m)}
abbrev Bl (d t : ℕ) := {h : Fin d → ℕ // wt h < t}

theorem cdWt {d} (h : Fin d → ℕ) (i : Fin d) : h i ≤ wt h := single_le_sum (fun j _ ↦ Nat.zero_le (h j)) (mem_univ i)
instance (d t : ℕ) : Fintype (Bl d t) :=
  Fintype.ofInjective (fun (h : Bl d t) (i : Fin d) ↦ (⟨h.val i, (cdWt _ i).trans_lt h.2⟩ : Fin t))
    fun _ _ e ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun e i))

def aEq (d q m : ℕ) : AA d q m ≃ (Σ h : Bl d (m * q * q), Fin (((2 * q - 1) * m) * q - wt h.1)) where
  toFun a := ⟨⟨a.val.1, a.2.2⟩, ⟨a.val.2, by change a.val.2 < _ - wt a.val.1; have := a.2.1; omega⟩⟩
  invFun a := ⟨(a.1.1, a.2.val), by have := a.2.isLt; exact ⟨by change wt a.1.1 + a.2.val < _; omega, a.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance (d q m : ℕ) : Fintype (AA d q m) := Fintype.ofEquiv _ (aEq d q m).symm

def loEq (d q m : ℕ) : Lo d q m ≃ Bl (d + 1) ((2 * q - 1) * m) where
  toFun a := ⟨Fin.cons a.val.2 a.val.1, by simpa [wt, Fin.sum_univ_succ, add_comm] using a.2⟩
  invFun h := ⟨(fun i ↦ h.val i.succ, h.val 0), by simpa [wt, Fin.sum_univ_succ, add_comm] using h.2⟩
  left_inv _ := Subtype.ext (Prod.ext (by simp) (by simp))
  right_inv _ := Subtype.ext (funext (Fin.cases (by simp) fun _ ↦ by simp))
instance (d q m : ℕ) : Fintype (Lo d q m) := Fintype.ofEquiv _ (loEq d q m).symm

instance (d q m : ℕ) : Fintype (Hi d q m) :=
  Fintype.ofInjective (fun (a : Hi d q m) ↦ (⟨⟨a.val.1, a.2.1⟩, ⟨a.val.2, Nat.lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt a.2.2.2)⟩⟩ :
      Σ _ : Bl d (m * q), Fin ((2 * q - 1) * m)))
    fun _ _ e ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) e) (congrArg (fun z ↦ z.2.val) e))

def slEq (d t : ℕ) : Bl d (t + 1) ≃ {h : Fin (d + 1) → ℕ // ∑ i, h i = t} where
  toFun h := ⟨Fin.cons (t - wt h.val) h.val, by have := h.2; simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; change t - wt h.val + wt h.val = t; omega⟩
  invFun h := ⟨fun j ↦ h.val j.succ, by have := h.2; rw [Fin.sum_univ_succ] at this; change (∑ i : Fin d, h.val i.succ) < t + 1; omega⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv h := Subtype.ext (funext (Fin.cases (by simp only [Fin.cons_zero, wt]; have := h.2; rw [Fin.sum_univ_succ] at this; omega) fun _ ↦ by simp))

theorem cBl (d t : ℕ) (ht : 0 < t) : Fintype.card (Bl d t) = (t + d - 1).choose d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Fintype.card_congr ((slEq d t).trans (Sym.equivNatSumOfFintype _ _).symm), Sym.card_sym_eq_choose, Fintype.card_fin]
  simp only [Nat.succ_eq_add_one]; rw [show d + 1 + t - 1 = d + t by omega, show t + 1 + d - 1 = d + t by omega, Nat.choose_symm_add]

def blFb (d t : ℕ) : Bl (d + 1) t ≃ (Σ h : Bl d t, Fin (t - wt h.val)) where
  toFun h := by
    have hp := h.2; change (∑ i, h.val i) < t at hp; rw [Fin.sum_univ_succ] at hp
    exact ⟨⟨fun j ↦ h.val j.succ, by change (∑ i : Fin d, h.val i.succ) < t; omega⟩, ⟨h.val 0, by change h.val 0 < t - ∑ i : Fin d, h.val i.succ; omega⟩⟩
  invFun a := ⟨Fin.cons a.2.val a.1.val, by have := a.2.isLt; have := a.1.2; simp only [wt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; change a.2.val + wt a.1.val < t; omega⟩
  left_inv _ := Subtype.ext (funext (Fin.cases rfl fun _ ↦ rfl))
  right_inv _ := rfl

theorem sSl (d t : ℕ) : ∑ h : Bl d t, (t - wt h.val) = Fintype.card (Bl (d + 1) t) := by
  rw [Fintype.card_congr (blFb d t), Fintype.card_sigma]; simp

theorem cA (d q m : ℕ) (hq : 2 ≤ q) :
    Fintype.card (AA d q m) = ((2 * q - 1) * m * q - m * q * q) * Fintype.card (Bl d (m * q * q)) + Fintype.card (Bl (d + 1) (m * q * q)) := by
  have hle : m * q * q ≤ (2 * q - 1) * m * q := Nat.mul_le_mul_right _ (by rw [Nat.mul_comm m]; exact Nat.mul_le_mul_right m (by omega))
  rw [Fintype.card_congr (aEq d q m), Fintype.card_sigma]; simp only [Fintype.card_fin]
  calc _ = ∑ h : Bl d (m * q * q), (((2 * q - 1) * m * q - m * q * q) + (m * q * q - wt h.val)) :=
        sum_congr rfl fun h _ ↦ by have := h.2; omega
    _ = _ := by rw [sum_add_distrib, sSl]; simp [mul_comm]

theorem wBl (d r : ℕ) (hd : 0 < d) (hr : 0 < r) : (∑ h : Bl d r, (wt h.val + 1)) ≤ d * Fintype.card (Bl (d + 1) r) := by
  have hh : (∑ h : Bl d r, (wt h.val + 1)) + Fintype.card (Bl (d + 1) r) = (r + 1) * Fintype.card (Bl d r) := by
    rw [← sSl, ← sum_add_distrib]
    calc _ = ∑ _h : Bl d r, (r + 1) := sum_congr rfl fun h _ ↦ by have := h.2; omega
      _ = _ := by simp [mul_comm]
  have hb : (r + d) * Fintype.card (Bl d r) = (d + 1) * Fintype.card (Bl (d + 1) r) := by
    rw [cBl _ _ hr, cBl _ _ hr]
    have e := Nat.add_one_mul_choose_eq (r + d - 1) d
    rw [show r + d - 1 + 1 = r + d by omega] at e; rwa [show r + (d + 1) - 1 = r + d by omega, mul_comm (d + 1)]
  have hl := Nat.mul_le_mul_right (Fintype.card (Bl d r)) (by omega : r + 1 ≤ r + d)
  rw [hb, ← hh, Nat.add_mul d 1, one_mul] at hl; omega

theorem hiW {d q m : ℕ} (hq : 2 ≤ q) (a : Hi d q m) : a.val.2 - ((2 * q - 1) * m - wt a.val.1) < wt a.val.1 - wt a.val.1 / q := by
  let s := wt a.val.1; let R := (2 * q - 1) * m
  have hR : m * q ≤ R := by dsimp [R]; rw [mul_comm m]; exact Nat.mul_le_mul_right m (by omega)
  have hs : s < m * q := a.2.1; have hl : R ≤ s + a.val.2 := a.2.2.1; have hh : q * a.val.2 + s < q * R := a.2.2.2; have he := Nat.mul_div_le s q; have hd := Nat.div_le_self s q
  have hb : a.val.2 < R - s / q := by by_contra! hc; have hc' := Nat.mul_le_mul_left q hc; rw [Nat.mul_sub] at hc'; omega
  change a.val.2 - (R - s) < s - s / q; omega

theorem wInq (s q : ℕ) (hq : 2 ≤ q) : q * (s - s / q) ≤ (q - 1) * (s + 1) := by
  have ht := Nat.mod_add_div s q; have hm := Nat.mod_lt s (by omega : 0 < q); have he := Nat.mul_div_le s q
  rw [Nat.mul_sub]
  have heq := Nat.sub_add_cancel (Nat.mul_le_mul_left q (Nat.div_le_self s q))
  nlinarith [congrArg (· * s) (by omega : q - 1 + 1 = q), Nat.le_of_lt_succ (show s % q < (q - 1) + 1 by omega)]

theorem cHi (d q m : ℕ) (hd : 0 < d) (hq : 2 ≤ q) (hm : 0 < m) :
    q * Fintype.card (Hi d q m) ≤ (q - 1) * d * Fintype.card (Bl (d + 1) (m * q)) := by
  let f (a : Hi d q m) : Σ h : Bl d (m * q), Fin (wt h.val - wt h.val / q) := ⟨⟨a.val.1, a.2.1⟩, ⟨_, hiW hq a⟩⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    have e : a.val.1 = b.val.1 := congrArg (fun z ↦ z.1.val) hab
    have ej : a.val.2 - ((2 * q - 1) * m - wt a.val.1) = b.val.2 - ((2 * q - 1) * m - wt b.val.1) := congrArg (fun z ↦ z.2.val) hab
    have ha := a.2.2.1; have hb := b.2.2.1; rw [e] at ej ha; exact Subtype.ext (Prod.ext e (by omega))
  have hc := Fintype.card_le_of_injective f hf; rw [Fintype.card_sigma] at hc; simp only [Fintype.card_fin] at hc
  calc _ ≤ q * ∑ h : Bl d (m * q), (wt h.val - wt h.val / q) := Nat.mul_le_mul_left _ hc
    _ ≤ (q - 1) * ∑ h : Bl d (m * q), (wt h.val + 1) := by rw [mul_sum, mul_sum]; exact sum_le_sum fun h _ ↦ wInq _ _ hq
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (wBl _ _ hd (Nat.mul_pos hm (by omega)))

theorem blLo (d t : ℕ) (ht : 0 < t) : t ^ d ≤ d.factorial * Fintype.card (Bl d t) := by
  rw [cBl _ _ ht, ← Nat.ascFactorial_eq_factorial_mul_choose']; exact Nat.pow_succ_le_ascFactorial _ _

theorem blUp (d t : ℕ) (ht : 0 < t) : d.factorial * Fintype.card (Bl d t) ≤ (t + d - 1) ^ d := by
  rw [cBl _ _ ht, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _

theorem finE (d q m K : ℕ) (hd : 0 < d) (hq : 2 ≤ q) (hm : 0 < m)
    (h : Fintype.card (AA d q m) ≤ K * Fintype.card (Lo d q m) + q ^ (d + 1) * Fintype.card (Hi d q m)) :
    q * ((d + 1) * ((q - 1) * m * q) * (m * q * q) ^ d + (m * q * q) ^ (d + 1)) ≤
      K * q * ((2 * q - 1) * m + d) ^ (d + 1) + q ^ (d + 1) * (q - 1) * d * (m * q + d) ^ (d + 1) := by
  have hr : 0 < m * q := Nat.mul_pos hm (by omega); have hs : 0 < m * q * q := Nat.mul_pos hr (by omega)
  have hR : 0 < (2 * q - 1) * m := Nat.mul_pos (by omega) hm
  have e : (2 * q - 1) * m * q - m * q * q = (q - 1) * m * q := by
    rw [show 2 * q - 1 = q + (q - 1) by omega, add_mul, add_mul, mul_comm q m, Nat.add_sub_cancel_left]
  have ha : (d + 1) * ((q - 1) * m * q) * (m * q * q) ^ d + (m * q * q) ^ (d + 1) ≤ (d + 1).factorial * Fintype.card (AA d q m) := by
    rw [cA _ _ _ hq, e, Nat.mul_add]; refine Nat.add_le_add ?_ (blLo (d + 1) _ hs)
    have hb := Nat.mul_le_mul_left ((d + 1) * ((q - 1) * m * q)) (blLo d _ hs)
    rw [Nat.factorial_succ]; simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb
  have hl : (d + 1).factorial * Fintype.card (Lo d q m) ≤ ((2 * q - 1) * m + d) ^ (d + 1) := by
    rw [Fintype.card_congr (loEq d q m)]; simpa only [Nat.add_succ_sub_one] using blUp (d + 1) _ hR
  have hh : q * (d + 1).factorial * Fintype.card (Hi d q m) ≤ (q - 1) * d * (m * q + d) ^ (d + 1) := calc
    _ = (d + 1).factorial * (q * Fintype.card (Hi d q m)) := by ring
    _ ≤ (d + 1).factorial * ((q - 1) * d * Fintype.card (Bl (d + 1) (m * q))) := Nat.mul_le_mul_left _ (cHi _ _ _ hd hq hm)
    _ = (q - 1) * d * ((d + 1).factorial * Fintype.card (Bl (d + 1) (m * q))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [Nat.add_succ_sub_one] using blUp (d + 1) _ hr)
  calc _ ≤ q * ((d + 1).factorial * Fintype.card (AA d q m)) := Nat.mul_le_mul_left _ ha
    _ ≤ q * ((d + 1).factorial * (K * Fintype.card (Lo d q m) + q ^ (d + 1) * Fintype.card (Hi d q m))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = K * q * ((d + 1).factorial * Fintype.card (Lo d q m)) + q ^ (d + 1) * (q * (d + 1).factorial * Fintype.card (Hi d q m)) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using Nat.add_le_add (Nat.mul_le_mul_left (K * q) hl) (Nat.mul_le_mul_left (q ^ (d + 1)) hh)

open Filter Topology in
theorem fin {d q K : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (h : ∀ m : ℕ, 0 < m → Fintype.card (AA d q m) ≤ K * Fintype.card (Lo d q m) + q ^ (d + 1) * Fintype.card (Hi d q m)) :
    (q : ℚ) ^ (d + 1) / (2 - 1 / (q : ℚ)) ^ d ≤ K := by
  let Q : ℚ := q; let D : ℚ := d; let N : ℚ := K
  have hQ : 2 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ0 : 0 < Q := by linarith
  have hP : 0 < 2 * Q - 1 := by linarith
  have hlm : Tendsto (fun m : ℕ ↦ D / (m : ℚ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eQ : Tendsto (fun m : ℕ ↦ Q + D / (m : ℚ)) atTop (𝓝 Q) := by simpa using tendsto_const_nhds.add hlm
  have eP : Tendsto (fun m : ℕ ↦ (2 * Q - 1) + D / (m : ℚ)) atTop (𝓝 (2 * Q - 1)) := by simpa using tendsto_const_nhds.add hlm
  let L := Q * ((D + 1) * ((Q - 1) * Q) * (Q * Q) ^ d + (Q * Q) ^ (d + 1))
  have main : L ≤ N * Q * (2 * Q - 1) ^ (d + 1) + Q ^ (d + 1) * (Q - 1) * D * Q ^ (d + 1) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_const_nhds.mul (eP.pow _)).add (tendsto_const_nhds.mul (eQ.pow _))) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    change L ≤ N * Q * ((2 * Q - 1) + D / (m : ℚ)) ^ (d + 1) + Q ^ (d + 1) * (Q - 1) * D * (Q + D / (m : ℚ)) ^ (d + 1)
    have hq1 : 1 ≤ q := by omega
    have h2q : 1 ≤ 2 * q := by omega
    have est := finE d q m K hd hq hm (h m hm)
    have estQ : Q * ((D + 1) * ((Q - 1) * m * Q) * (m * Q * Q) ^ d + (m * Q * Q) ^ (d + 1)) ≤
        N * Q * ((2 * Q - 1) * m + D) ^ (d + 1) + Q ^ (d + 1) * (Q - 1) * D * ((m : ℚ) * Q + D) ^ (d + 1) := by
      dsimp [Q, D, N]; exact_mod_cast (by simpa only [Nat.cast_ofNat] using est)
    have hmp : 0 < (m : ℚ) := by exact_mod_cast hm
    refine (mul_le_mul_iff_left₀ (pow_pos hmp (d + 1))).mp ?_
    calc L * (m : ℚ) ^ (d + 1) = Q * ((D + 1) * ((Q - 1) * m * Q) * (m * Q * Q) ^ d + (m * Q * Q) ^ (d + 1)) := by
          dsimp [L]; simp only [pow_succ, mul_pow]; ring
      _ ≤ _ := estQ
      _ = _ := by
          rw [show (2 * Q - 1) * m + D = ((2 * Q - 1) + D / (m : ℚ)) * m by field_simp,
            show (m : ℚ) * Q + D = (Q + D / (m : ℚ)) * m by field_simp, mul_pow, mul_pow]; ring
  change Q ^ (d + 1) / (2 - 1 / Q) ^ d ≤ N; rw [show 2 - 1 / Q = (2 * Q - 1) / Q by field_simp]
  refine (div_le_iff₀ (pow_pos (div_pos hP hQ0) _)).2 ?_; rw [div_pow, ← mul_div_assoc]
  refine (le_div_iff₀ (pow_pos hQ0 _)).2 ((mul_le_mul_iff_right₀ (mul_pos hQ0 hP)).1 ?_)
  dsimp [L] at main; simp only [pow_succ, mul_pow] at main ⊢; nlinarith only [main]

theorem dimBd {F : Type*} [Field F] [Fintype F] {d : ℕ} (K : Finset (Fin (d + 1) → F)) (hK : Kakeya.IsKakeyaFinite K) (m : ℕ) :
    Fintype.card (AA d (Fintype.card F) m) ≤
      K.card * Fintype.card (Lo d (Fintype.card F) m) + Fintype.card F ^ (d + 1) * Fintype.card (Hi d (Fintype.card F) m) := by
  let q := Fintype.card F; let r := m * q; let B := (2 * q - 1) * m
  choose base hbase using fun b : Fin d → F ↦ hK (dr b) fun h ↦ by have := congrFun h 0; simp [dr] at this
  let pt (b : Fin d → F) (t : F) := base b + t • dr b
  let I := AA d q m; let a (u : I) := pws u.val
  let J := (K × Lo d q m) ⊕ (((Fin d → F) × F) × Hi d q m)
  let L : (I → F) →ₗ[F] (J → F) := {
    toFun := fun c row ↦ ∑ u, c u * match row with
      | .inl (p, e) => sym (a u) (pws e.val) p.val
      | .inr ((b, t), ij) => (tm (a u) (ord ij.val.1) (pt b t) (dr b)).coeff ij.val.2
    map_add' := fun _ _ ↦ by ext j; simp [add_mul, sum_add_distrib]
    map_smul' := fun _ _ ↦ by ext j; simp [mul_assoc, mul_sum] }
  have hiL : Function.Injective L := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun c hc ↦ rec (fun u : I ↦ u.val) Subtype.val_injective (r := r)
      (fun u ↦ by change wt u.val.1 < q * (m * q); rw [mul_comm q (m * q)]; exact u.property.2) c base fun b i hi ↦ ?_)
    refine lnZ (B := B) _ _ _ _ _
      (fun u ↦ by rw [wtP]; change wt u.val.1 + u.val.2 < q * B; rw [mul_comm q B]; exact u.property.1)
      fun t j hj ↦ ?_
    change (jt a c (ord i) (pt b t) (dr b)).coeff j = 0; rw [wtO] at hj
    by_cases hs : wt i + j < B
    · refine loJt (B := B * q) a c (ord i) (pt b t) (dr b) j
        (fun u k ↦ by
          have hh : a u k ≤ wt (a u) := single_le_sum (fun l _ ↦ Nat.zero_le (a u l)) (mem_univ k)
          have hdeg : wt (a u) < B * q := by rw [show a u = pws u.val from rfl, wtP]; exact u.property.1
          exact hh.trans_lt hdeg)
        fun e he ↦ ?_
      let v := (fun l : Fin d ↦ e l.succ, e 0)
      have hv : pws v = e := funext (Fin.cases (by simp [pws, v]) fun _ ↦ by simp [pws, v])
      have H := congrFun hc (Sum.inl (⟨pt b t, hbase b t⟩, ⟨v, by rw [← wtP, hv, he, wtO]; exact hs⟩))
      change lCof a c (pws v) (pt b t) = 0 at H; rwa [hv] at H
    · rw [jtCf]; exact congrFun hc (Sum.inr ((b, t), ⟨(i, j), hi, Nat.le_of_not_gt hs, hj⟩))
  have hrk := LinearMap.finrank_le_finrank_of_injective hiL
  simp only [Module.finrank_fintype_fun_eq_card] at hrk
  simpa [I, J, q, Fintype.card_prod, Fintype.card_fun, pow_succ] using hrk

end
end KK

theorem OMA.solution : type_of% @Kakeya.kakeya_finite := by
  intro F _ _ n hn K hK
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases d with
  | zero =>
    obtain ⟨a, ha⟩ := hK (fun _ ↦ 1) fun h ↦ by simpa using congrFun h (0 : Fin 1)
    have hcd := Fintype.card_le_of_injective (fun t : F ↦ (⟨_, ha t⟩ : K)) fun _ _ h ↦ by simpa using congrArg (fun z : K ↦ z.val 0) h
    rw [Fintype.card_coe] at hcd
    simpa using (by exact_mod_cast hcd : (Fintype.card F : ℚ) ≤ K.card)
  | succ d =>
    simpa using KK.fin (d := d + 1) (K := K.card) (by omega) Fintype.one_lt_card fun m _ ↦ KK.dimBd K hK m
