import OMAStatements.S_mo_344212

-- Credit: @Qianfanshuihe
-- MO 344212. Group the quotient monomials by total PBW degree.

namespace OMA.S_mo_344212
open MvPolynomial
variable {r : ℕ}
open MonomialOrder

theorem commHead_mul {P X : MvPolynomial (Fin r) ℤ} (hP : P ≠ 0) (hX : X ≠ 0) :
    commHead P (P * X) = degLex.leadingTerm X := by
  rw [commHead, degLex.degree_mul hP hX, add_tsub_cancel_left, degLex.leadingCoeff_mul,
    Int.mul_ediv_cancel_left _ (degLex.leadingCoeff_ne_zero_iff.mpr hP)]
  rfl

theorem commSupport_erase (X : MvPolynomial (Fin r) ℤ) :
    (X - degLex.leadingTerm X).support = X.support.erase (degLex.degree X) := by
  ext d
  rw [Finset.mem_erase, mem_support_iff, mem_support_iff, coeff_sub,
    MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, coeff_monomial]
  by_cases h : d = degLex.degree X
  · simp [h]
  · simp [h, Ne.symm h]

theorem commDiv_mul {P X : MvPolynomial (Fin r) ℤ} {fuel : ℕ}
    (hP : P ≠ 0) (hX : X.support.card ≤ fuel) :
    commDiv P (P * X) fuel = X := by
  induction fuel generalizing X with
  | zero =>
    have hz := support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX))
    rw [commDiv, hz]
  | succ n ih =>
    by_cases hz : X = 0
    · simp [hz, commDiv]
    have ht : (X - degLex.leadingTerm X).support.card ≤ n := by
      rw [commSupport_erase, Finset.card_erase_of_mem (degLex.degree_mem_support hz)]
      exact Nat.sub_le_iff_le_add.mpr hX
    rw [commDiv, if_neg (mul_ne_zero hP hz)]
    dsimp only
    rw [commHead_mul hP hz, ← mul_sub, ih ht, add_sub_cancel]

theorem strip_support {r : ℕ} (p : MvPolynomial (Fin r) ℤ) :
    (p - homogeneousComponent p.totalDegree p).support =
      p.support.filter (fun a => a.degree ≠ p.totalDegree) := by
  ext a
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent, Finset.mem_filter, mem_support_iff]
  by_cases h : a.degree = p.totalDegree <;> simp [h]

theorem layerCount_strip {r : ℕ} {p : MvPolynomial (Fin r) ℤ} (hp : p ≠ 0) :
    layerCount (p - homogeneousComponent p.totalDegree p) + 1 = layerCount p := by
  unfold layerCount
  rw [strip_support, ← Finset.filter_image (p := fun d => d ≠ p.totalDegree), Finset.filter_ne']
  apply Finset.card_erase_add_one
  obtain ⟨a, ha, hd⟩ := p.support.exists_mem_eq_sup (by simpa) (fun a => a.degree)
  exact Finset.mem_image.mpr ⟨a, ha, hd.symm⟩

theorem layerCount_le {r : ℕ} (p : MvPolynomial (Fin r) ℤ) :
    layerCount p ≤ p.totalDegree + 1 := by
  calc
    layerCount p ≤ (Finset.range (p.totalDegree + 1)).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_totalDegree ha))
    _ = p.totalDegree + 1 := Finset.card_range _

theorem top_mul {r : ℕ} (p q : MvPolynomial (Fin r) ℤ) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  have hh := (homogeneousComponent_isHomogeneous p.totalDegree p).mul
    (homogeneousComponent_isHomogeneous q.totalDegree q)
  rw [← homogeneousComponent_eq_self hh]
  ext a
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  split
  next ha =>
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hp : coeff x.1 p = 0
    · simp [hp]
    by_cases hq : coeff x.2 q = 0
    · simp [hq]
    have hp' : x.1.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hp)
    have hq' : x.2.degree ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr hq)
    rw [← Finset.mem_antidiagonal.mp hx, map_add] at ha
    rw [if_pos (show x.1.degree = p.totalDegree by omega),
      if_pos (show x.2.degree = q.totalDegree by omega)]
  next => rfl

theorem totalDegree_mul_add_low {r : ℕ} {p q e : MvPolynomial (Fin r) ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (he : e = 0 ∨ e.totalDegree < p.totalDegree + q.totalDegree) :
    (p * q + e).totalDegree = p.totalDegree + q.totalDegree := by
  rw [← totalDegree_mul_of_isDomain hp hq] at he ⊢
  rcases he with rfl | he
  · rw [add_zero]
  · exact totalDegree_add_eq_left_of_totalDegree_lt he

theorem mul_add_low_ne_zero {r : ℕ} {p q e : MvPolynomial (Fin r) ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (he : e = 0 ∨ e.totalDegree < p.totalDegree + q.totalDegree) :
    p * q + e ≠ 0 := by
  have hd := totalDegree_mul_add_low hp hq he
  rcases he with rfl | he
  · rw [add_zero]
    exact mul_ne_zero hp hq
  intro h
  rw [h, totalDegree_zero] at hd
  omega

theorem support_card_le_box {r : ℕ} {f : MvPolynomial (Fin r) ℤ} {D : ℕ}
    (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ r := by
  let enc : f.support → Fin r → Fin (D + 1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.property).trans
      ((degreeOf_le_totalDegree f i).trans h))⟩
  have hi : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc hi

private theorem top_witness {r : ℕ} {f : MvPolynomial (Fin r) ℤ} (hf : f ≠ 0) :
    ∃ a ∈ f.support, f.totalDegree = a.degree := by
  exact f.support.exists_mem_eq_sup (by simpa) (fun a => a.degree)

theorem top_ne {r : ℕ} {f : MvPolynomial (Fin r) ℤ} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨a, ha, hd⟩ := top_witness hf
  intro h
  have hc := congrArg (coeff a) h
  rw [coeff_homogeneousComponent, if_pos hd.symm, coeff_zero] at hc
  exact mem_support_iff.mp ha hc

theorem top_degree_le {r : ℕ} (f : MvPolynomial (Fin r) ℤ) :
    (homogeneousComponent f.totalDegree f).totalDegree ≤ f.totalDegree := by
  apply totalDegree_le_of_support_subset
  rw [support_homogeneousComponent]
  exact Finset.filter_subset _ _

private def Low (d : ℕ) (p : Poly r) := p = 0 ∨ p.totalDegree < d

private lemma low_zero (d : ℕ) : Low d (0 : Poly r) := Or.inl rfl

private lemma low_add {d : ℕ} {p q : Poly r} (hp : Low d p) (hq : Low d q) :
    Low d (p + q) := by
  rcases hp with rfl | hp
  · rwa [zero_add]
  rcases hq with rfl | hq
  · rw [add_zero]; exact Or.inr hp
  exact Or.inr ((totalDegree_add _ _).trans_lt (max_lt hp hq))

private lemma low_smul {d : ℕ} {p : Poly r} (a : ℤ) (hp : Low d p) :
    Low d (a • p) := by
  rcases hp with rfl | hp
  · exact Or.inl (smul_zero _)
  exact Or.inr ((totalDegree_smul_le _ _).trans_lt hp)

private lemma low_sum {I : Type} {d : ℕ} (s : Finset I) (f : I → Poly r)
    (h : ∀ i ∈ s, Low d (f i)) : Low d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact low_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact low_add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

private noncomputable def word (w : List (Fin r)) : Poly r := (w.map fun i => X i).prod

private lemma word_bound (w : List (Fin r)) : (word w).totalDegree ≤ w.length := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    change ((X i : Poly r) * word w).totalDegree ≤ w.length + 1
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X, add_comm]
    exact Nat.add_le_add_right ih _

private lemma word_exists (a : Fin r →₀ ℕ) :
    ∃ w : List (Fin r), w.Pairwise (· ≤ ·) ∧ w.length = a.degree ∧
      word w = (monomial a 1 : Poly r) := by
  have raw : ∃ w : List (Fin r), w.length = a.degree ∧ word w = (monomial a 1 : Poly r) := by
    induction a using Finsupp.induction₂ with
    | zero => exact ⟨[], by simp, by simp [word]⟩
    | add_single i b f _ _ ih =>
      obtain ⟨w, hw, ew⟩ := ih
      refine ⟨w ++ List.replicate b i, by simp [hw, map_add], ?_⟩
      rw [monomial_add_single, ← ew]
      simp [word]
  obtain ⟨w, hw, ew⟩ := raw
  let cmp : Fin r → Fin r → Bool := fun i j => decide (i ≤ j)
  have hp := List.mergeSort_perm w cmp
  refine ⟨w.mergeSort cmp, ?_, hp.length_eq.trans hw, ?_⟩
  · have h := List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total) w
    simpa only [cmp, decide_eq_true_eq] using h
  · exact (hp.map (fun i => (X i : Poly r))).prod_eq.trans ew

section Word
variable {A : Type} [Ring A] (x : Fin r → A) (B : Poly r ≃ₗ[ℤ] A)

private def valW (w : List (Fin r)) : A := (w.map x).prod

private lemma val_append (w t : List (Fin r)) : valW x (w ++ t) = valW x w * valW x t := by
  simp [valW]

private lemma perm_low (br : ∀ i j, ∃ c : Fin r → ℤ,
    x i * x j - x j * x i = ∑ k, c k • x k)
    (d : ℕ) (prev : ∀ w : List (Fin r), w.length < d →
      Low d (B.symm (valW x w))) {u v : List (Fin r)} (hp : u.Perm v) :
    ∀ t : List (Fin r), t.length + u.length = d →
      Low d (B.symm (valW x (t ++ u)) - B.symm (valW x (t ++ v))) := by
  induction hp with
  | nil => intro t _; rw [sub_self]; exact low_zero _
  | @cons i u v _ ih =>
    intro t hd
    simpa only [List.append_assoc, List.singleton_append] using
      ih (t ++ [i]) (by simp at hd ⊢; omega)
  | @trans u v z uv _ h1 h2 =>
    intro t hd
    rw [← sub_add_sub_cancel _ (B.symm (valW x (t ++ v))) _]
    exact low_add (h1 t hd) (h2 t (by rw [← uv.length_eq]; exact hd))
  | swap i j u =>
    intro t hd
    obtain ⟨c, hc⟩ := br j i
    have eq : valW x (t ++ j :: i :: u) - valW x (t ++ i :: j :: u) =
        ∑ k, c k • valW x (t ++ k :: u) := by
      calc
        _ = valW x t * (x j * x i - x i * x j) * valW x u := by
          simp only [valW, List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_sub, sub_mul, mul_assoc]
        _ = _ := by
          rw [hc, Finset.mul_sum, Finset.sum_mul]
          simp only [valW, List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_smul_comm,
            smul_mul_assoc, mul_assoc]
    rw [← map_sub, eq, map_sum]
    apply low_sum
    intro k _
    rw [map_smul]
    exact low_smul _ (prev _ (by simp at hd ⊢; omega))

private lemma word_low (br : ∀ i j, ∃ c : Fin r → ℤ,
    x i * x j - x j * x i = ∑ k, c k • x k)
    (ord : ∀ w : List (Fin r), w.Pairwise (· ≤ ·) → B (word w) = valW x w)
    (w : List (Fin r)) : Low w.length (B.symm (valW x w) - word w) := by
  induction w using WellFounded.induction (measure (List.length (α := Fin r))).wf with
  | h w ih =>
    let cmp : Fin r → Fin r → Bool := fun i j => decide (i ≤ j)
    have hp := List.mergeSort_perm w cmp
    have hs : (w.mergeSort cmp).Pairwise (· ≤ ·) := by
      have hh := List.pairwise_mergeSort (le := cmp)
        (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total) w
      simpa only [cmp, decide_eq_true_eq] using hh
    have prev : ∀ t : List (Fin r), t.length < w.length → Low w.length (B.symm (valW x t)) := by
      intro t ht
      have h := ih t ht
      have hl : Low w.length (B.symm (valW x t) - word t) :=
        h.imp_right (fun a => a.trans ht)
      simpa only [sub_add_cancel] using
        low_add hl (show Low w.length (word t) from Or.inr ((word_bound t).trans_lt ht))
    have e : word (w.mergeSort cmp) = word w := (hp.map (fun i => (X i : Poly r))).prod_eq
    have h := perm_low x B br w.length prev hp.symm [] (by simp)
    simpa only [List.nil_append, ← ord _ hs, LinearEquiv.symm_apply_apply, e] using h

private lemma product_low (br : ∀ i j, ∃ c : Fin r → ℤ,
    x i * x j - x j * x i = ∑ k, c k • x k)
    (ord : ∀ w : List (Fin r), w.Pairwise (· ≤ ·) → B (word w) = valW x w)
    (p q : Poly r) :
    Low (p.totalDegree + q.totalDegree) (B.symm (B p * B q) - p*q) := by
  let err : Poly r → Poly r → Poly r := fun a b => B.symm (B a * B b) - a*b
  let D := p.totalDegree + q.totalDegree
  have left (s : Finset (Fin r →₀ ℕ)) (f : (Fin r →₀ ℕ) → Poly r) (t : Poly r) :
      err (∑ i ∈ s, f i) t = ∑ i ∈ s, err (f i) t := by
    simp only [err, map_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have right (s : Finset (Fin r →₀ ℕ)) (f : (Fin r →₀ ℕ) → Poly r) (t : Poly r) :
      err t (∑ i ∈ s, f i) = ∑ i ∈ s, err t (f i) := by
    simp only [err, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  change Low D (err p q)
  conv => arg 2; arg 1; rw [p.as_sum]
  rw [left]
  apply low_sum
  intro i hi
  conv => arg 2; arg 2; rw [q.as_sum]
  rw [right]
  apply low_sum
  intro j hj
  obtain ⟨u, hu, lu, eu⟩ := word_exists i
  obtain ⟨v, hv, lv, ev⟩ := word_exists j
  have mono {a : Fin r →₀ ℕ} {w : List (Fin r)} (c : ℤ)
      (he : word w = monomial a 1) : monomial a c = c • word w := by
    rw [he, ← map_smul, smul_eq_mul, mul_one]
  have esc (a b : ℤ) : err (a • word u) (b • word v) = a • b • err (word u) (word v) := by
    simp only [err, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm b a]
  rw [mono _ eu, mono _ ev, esc]
  apply low_smul
  apply low_smul
  have h := word_low x B br ord (u ++ v)
  have lb : (u ++ v).length ≤ D := by
    rw [List.length_append, lu, lv]
    exact Nat.add_le_add (le_totalDegree hi) (le_totalDegree hj)
  have e : word (u ++ v) = word u * word v := by simp [word]
  change Low D (B.symm (B (word u) * B (word v)) - word u * word v)
  rw [ord u hu, ord v hv, ← val_append, ← e]
  exact h.imp_right fun a => a.trans_le lb

end Word

section PBW
variable {L : Type} [LieRing L] [LieAlgebra ℤ L]
  (b : Module.Basis (Fin r) ℤ L) (B : Poly r ≃ₗ[ℤ] UniversalEnvelopingAlgebra ℤ L)

private lemma pbw_low (hB : orderedPBW b B) (p q : Poly r) :
    Low (p.totalDegree + q.totalDegree) (B.symm (B p * B q) - p*q) := by
  let _ : LieRing (UniversalEnvelopingAlgebra ℤ L) := LieRing.ofAssociativeRing
  let x : Fin r → UniversalEnvelopingAlgebra ℤ L := fun i => UniversalEnvelopingAlgebra.ι ℤ (b i)
  have br : ∀ i j, ∃ c : Fin r → ℤ, x i * x j - x j * x i = ∑ k, c k • x k := by
    intro i j
    refine ⟨fun k => b.repr ⁅b i, b j⁆ k, ?_⟩
    have h := congrArg (UniversalEnvelopingAlgebra.ι ℤ)
      (b.sum_repr ⁅b i, b j⁆)
    rw [map_sum, LieHom.map_lie] at h
    simp only [map_zsmul] at h
    exact h.symm
  exact product_low x B br hB p q

end PBW

section Divide
variable {L : Type} [LieRing L] [LieAlgebra ℤ L]
  {b : Module.Basis (Fin r) ℤ L} {B : Poly r ≃ₗ[ℤ] UniversalEnvelopingAlgebra ℤ L}

private lemma whole_layer (hB : orderedPBW b B) {p t : Poly r}
    (hp : p ≠ 0) (ht : t ≠ 0) :
    pbwMul B p t ≠ 0 ∧ (pbwMul B p t).totalDegree = p.totalDegree + t.totalDegree ∧
    layer p (pbwMul B p t) = homogeneousComponent t.totalDegree t := by
  let e := pbwMul B p t - p * t
  have he : e = 0 ∨ e.totalDegree < p.totalDegree + t.totalDegree := pbw_low b B hB p t
  have eq : pbwMul B p t = p * t + e := (add_sub_cancel _ _).symm
  have hd := totalDegree_mul_add_low hp ht he
  have hz : homogeneousComponent (p.totalDegree + t.totalDegree) e = 0 := by
    rcases he with he | he
    · rw [he, map_zero]
    · exact homogeneousComponent_eq_zero _ _ he
  rw [eq]
  refine ⟨mul_add_low_ne_zero hp ht he, hd, ?_⟩
  rw [layer, hd, map_add, hz, add_zero, top_mul, Nat.add_sub_cancel_left]
  exact commDiv_mul (top_ne hp) (support_card_le_box (top_degree_le t))

private lemma recover_exact (hB : orderedPBW b B) {p : Poly r} (hp : p ≠ 0)
    (n : ℕ) (t : Poly r) (hn : layerCount t ≤ n) :
    recover B p (pbwMul B p t) n = (t, layerCount t) := by
  induction n generalizing t with
  | zero =>
    by_cases ht : t = 0
    · simp [ht, layerCount, recover]
    rw [← layerCount_strip ht] at hn
    omega
  | succ n ih =>
    by_cases ht : t = 0
    · simp [ht, layerCount, recover, pbwMul]
    obtain ⟨h0, _, htop⟩ := whole_layer hB hp ht
    have hc := layerCount_strip ht
    let a := homogeneousComponent t.totalDegree t
    have hs : pbwMul B p t - pbwMul B p a = pbwMul B p (t - a) := by
      simp only [pbwMul, map_sub, mul_sub]
    have hrec := ih (t - a) (by dsimp [a]; omega)
    rw [recover, if_neg h0]
    dsimp only
    rw [htop, hs, hrec]
    exact Prod.ext (add_sub_cancel _ _) hc

end Divide

end OMA.S_mo_344212

open OMA.S_mo_344212

theorem OMA.solution : type_of% @OMA.S_mo_344212.main := by
  intro r L _ _ b B hB p q t hp eq
  have he : q = pbwMul B p t := by rw [pbwMul, eq, B.symm_apply_apply]
  subst q
  have bound : layerCount t ≤ (pbwMul B p t).totalDegree - p.totalDegree + 1 := by
    by_cases ht : t = 0
    · simp [ht, layerCount]
    rw [(whole_layer hB hp ht).2.1, Nat.add_sub_cancel_left]
    exact layerCount_le _
  exact ⟨recover_exact hB hp _ _ bound, bound⟩
