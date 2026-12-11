import OMAStatements.S_mo_247354
open OMA.S_mo_247354
open MvPolynomial BigOperators

namespace PlanePoints

abbrev H (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n

lemma hmem {n : ℕ} (f : H n) : (f : PlaneForm).IsHomogeneous n :=
  (mem_homogeneousSubmodule n _).mp f.property

lemma deg3 (a : Fin 3 →₀ ℕ) : a.degree = a 0 + a 1 + a 2 := by
  change a.sum (fun _ x => x) = _
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]

abbrev T (n : ℕ) := Σ a : Fin (n+1), Fin (n+1-a.val)

lemma cardT (n : ℕ) : Fintype.card (T n) = (n+2).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => n+1-j) (n+1)]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ']
    rw [show (n+1+2).choose 2 = (n+2).choose 2 + (n+2) by
      rw [show n+1+2 = (n+2).succ by omega, Nat.choose_succ_succ]
      simp [add_comm]]
    rw [← ih]
    simp only [Nat.sub_zero]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      omega

noncomputable def exps {n : ℕ} (q : T n) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![q.1.val, q.2.val, n-q.1.val-q.2.val]

lemma exps_val {n : ℕ} (q : T n) (i : Fin 3) :
    exps q i = (![q.1.val, q.2.val, n-q.1.val-q.2.val] : Fin 3 → ℕ) i := by
  exact congrArg (fun f : Fin 3 → ℕ => f i)
    (Finsupp.equivFunOnFinite.apply_symm_apply (![q.1.val, q.2.val, n-q.1.val-q.2.val] : Fin 3 → ℕ))

lemma exps_degree {n : ℕ} (q : T n) : (exps q).degree = n := by
  rw [deg3]
  simp [exps_val]
  have := q.2.isLt
  omega

lemma exps_inj {n : ℕ} : Function.Injective (@exps n) := by
  intro p q h
  have h0 := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h
  have h1 := congrArg (fun a : Fin 3 →₀ ℕ => a 1) h
  simp only [exps_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  cases p with
  | mk a b =>
    cases q with
    | mk c d =>
      have hac : a = c := Fin.ext h0
      subst c
      have hbd : b = d := Fin.ext h1
      subst d
      rfl

lemma exps_surj {n : ℕ} (a : Fin 3 →₀ ℕ) (ha : a.degree = n) :
    ∃ q : T n, exps q = a := by
  rw [deg3] at ha
  refine ⟨⟨⟨a 0, by omega⟩, ⟨a 1, by dsimp; omega⟩⟩, ?_⟩
  ext i
  fin_cases i <;> simp [exps_val] <;> omega

noncomputable def cf (n : ℕ) : H n →ₗ[ℂ] (T n → ℂ) where
  toFun p q := coeff (exps q) p.val
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp [coeff_smul]

lemma cf_inj (n : ℕ) : Function.Injective (cf n) := by
  intro p q h
  apply Subtype.ext
  ext a
  by_cases ha : a.degree = n
  · obtain ⟨j, rfl⟩ := exps_surj a ha
    exact congrFun h j
  · rw [(hmem p).coeff_eq_zero ha, (hmem q).coeff_eq_zero ha]

lemma cf_surj (n : ℕ) : Function.Surjective (cf n) := by
  classical
  intro z
  let f : T n → PlaneForm := fun q => monomial (exps q) (z q)
  refine ⟨⟨∑ q, f q, IsHomogeneous.sum _ _ _ (fun q _ => isHomogeneous_monomial _ (exps_degree q))⟩, ?_⟩
  funext q
  change coeff (exps q) (∑ j, f j) = _
  simp [f, coeff_sum, coeff_monomial, exps_inj.eq_iff]

noncomputable instance (n : ℕ) : Module.Finite ℂ (H n) :=
  Module.Finite.of_injective (cf n) (cf_inj n)

lemma rankH (n : ℕ) : Module.finrank ℂ (H n) = (n+2).choose 2 := by
  rw [(LinearEquiv.ofBijective (cf n) ⟨cf_inj n, cf_surj n⟩).finrank_eq, Module.finrank_pi, cardT]

lemma vanish {ι : Type*} (v : ι → Fin 3 → ℂ) :
    ∀ f ∈ Ideal.span {f : PlaneForm | f.IsHomogeneous f.totalDegree ∧
      ∀ i, eval (v i) f = 0}, ∀ i, eval (v i) f = 0 := by
  intro f hf i
  have h : Ideal.span {f : PlaneForm | f.IsHomogeneous f.totalDegree ∧
      ∀ i, eval (v i) f = 0} ≤ RingHom.ker (eval (v i)) :=
    Ideal.span_le.mpr (fun f hf => hf.2 i)
  exact h hf

lemma point_mem {s n : ℕ} {v : Fin s → Fin 3 → ℂ} {f : PlaneForm}
    (hf : f.IsHomogeneous n) (hv : ∀ i, eval (v i) f = 0) : f ∈ pointIdeal v := by
  by_cases hz : f = 0
  · simpa [hz]
  exact Ideal.subset_span ⟨by simpa [hf.totalDegree hz] using hf, hv⟩

noncomputable abbrev cut {s : ℕ} (v : Fin s → Fin 3 → ℂ) (k : ℕ) : Ideal PlaneForm :=
  Ideal.span {f | f ∈ pointIdeal v ∧ f.IsHomogeneous f.totalDegree ∧ f.totalDegree ≤ k}

lemma cut_le {s k : ℕ} (v : Fin s → Fin 3 → ℂ) : cut v k ≤ pointIdeal v :=
  Ideal.span_le.mpr (fun _ h => h.1)

lemma cut_mono {s k l : ℕ} (v : Fin s → Fin 3 → ℂ) (h : k ≤ l) : cut v k ≤ cut v l :=
  Ideal.span_mono (fun _ hf => ⟨hf.1, hf.2.1, hf.2.2.trans h⟩)

lemma cut_mem {s n k : ℕ} {v : Fin s → Fin 3 → ℂ} {f : PlaneForm}
    (hf : f.IsHomogeneous n) (hv : ∀ i, eval (v i) f = 0) (hn : n ≤ k) :
    f ∈ cut v k := by
  by_cases hz : f = 0
  · simpa [hz]
  have hd := hf.totalDegree hz
  exact Ideal.subset_span ⟨point_mem hf hv, hd ▸ hf, hd.symm ▸ hn⟩

lemma hom_prod {ι : Type*} (S : Finset ι) (f : ι → PlaneForm)
    (h : ∀ i ∈ S, (f i).IsHomogeneous 1) : (∏ i ∈ S, f i).IsHomogeneous S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin 3) ℂ
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma cast_sub_ne {a b : ℕ} (h : a ≠ b) : (a : ℂ) - (b : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (fun he => h (Nat.cast_injective he))


lemma good_line {s : ℕ} (v : Fin s → Fin 3 → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ L : PlaneForm, L.IsHomogeneous 1 ∧ ∀ i, eval (v i) L ≠ 0 := by
  classical
  let p : Fin s → Polynomial ℂ := fun i =>
    Polynomial.C (v i 0) + Polynomial.C (v i 1) * Polynomial.X +
      Polynomial.C (v i 2) * Polynomial.X ^ 2
  have hp (i : Fin s) : p i ≠ 0 := by
    intro he
    apply hv i
    funext j
    fin_cases j
    · simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using
        congrArg (fun q : Polynomial ℂ => q.coeff 0) he
    · simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using
        congrArg (fun q : Polynomial ℂ => q.coeff 1) he
    · simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using
        congrArg (fun q : Polynomial ℂ => q.coeff 2) he
  have hn : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have he : ∃ t : ℂ, Polynomial.eval t (∏ i, p i) ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun t => by simpa using h t)
  obtain ⟨t, ht⟩ := he
  refine ⟨X 0 + C t * X 1 + C (t^2) * X 2,
    ((isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul t)).add
      ((isHomogeneous_X ℂ 2).C_mul (t^2)), ?_⟩
  intro i hi
  apply ht
  change Polynomial.evalRingHom t _ = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [p] at hi ⊢
  linear_combination hi

noncomputable def E {ι : Type*} (v : ι → Fin 3 → ℂ) (L : PlaneForm) (n : ℕ) :
    H n →ₗ[ℂ] (ι → ℂ) where
  toFun f i := eval (v i) f.val / eval (v i) L ^ n
  map_add' f g := by
    funext i
    change eval (v i) (f.val + g.val) / _ = _
    rw [map_add, add_div]
    rfl
  map_smul' c f := by
    funext i
    change eval (v i) (c • f.val) / _ = c * (eval (v i) f.val / _)
    rw [smul_eq_C_mul, map_mul, eval_C, mul_div_assoc]

lemma delta_onto {ι : Type*} [Fintype ι] (v : ι → Fin 3 → ℂ) (L : PlaneForm)
    (hL : ∀ i, eval (v i) L ≠ 0) (n : ℕ)
    (h : ∀ i, ∃ f : H n, eval (v i) f.val ≠ 0 ∧ ∀ j, j ≠ i → eval (v j) f.val = 0) :
    (E v L n).range = ⊤ := by
  classical
  choose f hne hz using h
  apply LinearMap.range_eq_top.mpr
  intro w
  refine ⟨∑ i, (w i / E v L n (f i) i) • f i, ?_⟩
  rw [map_sum]
  funext j
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · have hj : E v L n (f j) j ≠ 0 := div_ne_zero (hne j) (pow_ne_zero _ (hL j))
    exact div_mul_cancel₀ _ hj
  · intro i _ hi
    have hh : E v L n (f i) j = 0 := by
      change eval (v j) (f i).val / _ = 0
      rw [hz i j (Ne.symm hi), zero_div]
    rw [hh, mul_zero]
  · simp

lemma shift {ι : Type*} (v : ι → Fin 3 → ℂ) {L : PlaneForm} (hL : L.IsHomogeneous 1)
    (hnz : ∀ i, eval (v i) L ≠ 0) (n : ℕ) :
    (E v L n).range ≤ (E v L (n+1)).range := by
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨f.val * L, (hmem f).mul hL⟩, ?_⟩
  funext i
  change eval (v i) (f.val * L) / eval (v i) L ^ (n+1) =
    eval (v i) f.val / eval (v i) L ^ n
  rw [map_mul, pow_succ]
  exact mul_div_mul_right _ _ (hnz i)

lemma separates {s : ℕ} (v : Fin s → Fin 3 → ℂ) {L : PlaneForm}
    (hL : L.IsHomogeneous 1) (hnz : ∀ i, eval (v i) L ≠ 0)
    (hv : ∀ i j, i ≠ j → ∀ c : ℂ, c • v i ≠ v j) :
    (E v L (s-1)).range = ⊤ := by
  classical
  have sep (i j : Fin s) (hij : i ≠ j) :
      ∃ f : PlaneForm, f.IsHomogeneous 1 ∧ eval (v j) f = 0 ∧ eval (v i) f ≠ 0 := by
    let c := eval (v i) L / eval (v j) L
    have hne := hv j i hij.symm c
    have hcoord : ∃ k, v i k ≠ c * v j k := by
      by_contra! h
      exact hne (funext fun k => (h k).symm)
    obtain ⟨k, hk⟩ := hcoord
    refine ⟨X k - C (v j k / eval (v j) L) * L,
      (isHomogeneous_X ℂ k).sub (hL.C_mul _), ?_, ?_⟩
    · simp [div_mul_cancel₀ _ (hnz j)]
    · simp only [map_sub, map_mul, eval_X, eval_C]
      apply sub_ne_zero.mpr
      convert hk using 1
      dsimp [c]
      ring
  apply delta_onto v L hnz
  intro i
  let f (j : Fin s) : PlaneForm := if h : i ≠ j then (sep i j h).choose else 0
  have hf (j : Fin s) (hj : j ∈ Finset.univ.erase i) :
      (f j).IsHomogeneous 1 ∧ eval (v j) (f j) = 0 ∧ eval (v i) (f j) ≠ 0 := by
    have h : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simpa [f, h] using (sep i j h).choose_spec
  have hc : (Finset.univ.erase i).card = s-1 := by simp
  refine ⟨⟨∏ j ∈ Finset.univ.erase i, f j, hc ▸
    hom_prod _ _ (fun j hj => (hf j hj).1)⟩, ?_, ?_⟩
  · simp only [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => (hf j hj).2.2)
  · intro j hj
    simp only [map_prod]
    have hm : j ∈ Finset.univ.erase i := by simp [hj]
    exact Finset.prod_eq_zero hm (hf j hm).2.1


lemma mon_split (a : Fin 3 →₀ ℕ) {n : ℕ} (ha : a.degree = n+1) (c : ℂ) :
    ∃ i : Fin 3, ∃ g : H n, monomial a c = X i * g.val := by
  classical
  have hex : ∃ i, 0 < a i := by
    by_contra! h
    rw [deg3] at ha
    have := h 0
    have := h 1
    have := h 2
    omega
  obtain ⟨i, hi⟩ := hex
  have hh : Finsupp.single i 1 ≤ a := by
    intro j
    by_cases hj : i = j
    · subst j
      simpa using (Nat.succ_le_of_lt hi)
    · simp [Finsupp.single_apply, hj]
  let b := a - Finsupp.single i 1
  have hab : Finsupp.single i 1 + b = a := by
    rw [add_comm]
    exact tsub_add_cancel_of_le hh
  have hb : b.degree = n := by
    have he := congrArg (fun x : Fin 3 →₀ ℕ => x.degree) hab
    rw [map_add, Finsupp.degree_single, ha] at he
    omega
  refine ⟨i, ⟨monomial b c, isHomogeneous_monomial _ hb⟩, ?_⟩
  change monomial a c = monomial (Finsupp.single i 1) 1 * monomial b c
  rw [monomial_mul, hab, one_mul]

lemma reduce_form {s n : ℕ} (v : Fin s → Fin 3 → ℂ) {L : PlaneForm}
    (hL : L.IsHomogeneous 1) (hnz : ∀ i, eval (v i) L ≠ 0)
    (hE : (E v L (n+1)).range ≤ (E v L n).range)
    (J : Ideal PlaneForm)
    (hJ : ∀ f : H (n+1), (∀ i, eval (v i) f.val = 0) → f.val ∈ J)
    (f : H (n+2)) :
    ∃ h : H (n+1), f.val - L * h.val ∈ J := by
  classical
  have hm (a : Fin 3 →₀ ℕ) (ha : a ∈ f.val.support) :
      ∃ h : H (n+1), monomial a (coeff a f.val) - L * h.val ∈ J := by
    have hd : a.degree = n+2 := by
      by_contra hh
      exact (mem_support_iff.mp ha) ((hmem f).coeff_eq_zero hh)
    obtain ⟨j, g, hg⟩ := mon_split a hd _
    obtain ⟨q, hq⟩ := hE (Set.mem_range_self g)
    have hG : (g.val - L * q.val).IsHomogeneous (n+1) := by
      apply (hmem g).sub
      simpa [add_comm] using hL.mul (hmem q)
    have hV (i : Fin s) : eval (v i) (g.val - L * q.val) = 0 := by
      have hh := congrFun hq i
      change eval (v i) q.val / eval (v i) L ^ n =
        eval (v i) g.val / eval (v i) L ^ (n+1) at hh
      rw [pow_succ, div_eq_div_iff (pow_ne_zero _ (hnz i))
        (mul_ne_zero (pow_ne_zero _ (hnz i)) (hnz i))] at hh
      have he : eval (v i) q.val * eval (v i) L = eval (v i) g.val := by
        apply mul_right_cancel₀ (pow_ne_zero n (hnz i))
        linear_combination hh
      rw [map_sub, map_mul, mul_comm, he, sub_self]
    refine ⟨⟨X j * q.val, by simpa [add_comm] using (isHomogeneous_X ℂ j).mul (hmem q)⟩, ?_⟩
    change monomial a (coeff a f.val) - L * (X j * q.val) ∈ J
    rw [hg, show X j * g.val - L * (X j * q.val) = X j * (g.val - L * q.val) by ring]
    exact J.mul_mem_left _ (hJ ⟨_, hG⟩ hV)
  have hs (S : Finset (Fin 3 →₀ ℕ)) (hS : S ⊆ f.val.support) :
      ∃ h : H (n+1), (∑ a ∈ S, monomial a (coeff a f.val)) - L * h.val ∈ J := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a S ha ih =>
      obtain ⟨p, hp⟩ := hm a (hS (by simp))
      obtain ⟨q, hq⟩ := ih (fun b hb => hS (by simp [hb]))
      refine ⟨p + q, ?_⟩
      rw [Finset.sum_insert ha]
      change _ + _ - L * (p.val + q.val) ∈ J
      rw [show ∀ x y : PlaneForm, x + y - L * (p.val + q.val) =
        (x - L * p.val) + (y - L * q.val) by intros; ring]
      exact J.add_mem hp hq
  obtain ⟨h, hh⟩ := hs f.val.support (fun _ hx => hx)
  exact ⟨h, by rwa [← as_sum f.val] at hh⟩

lemma reduce_eval {s n : ℕ} (v : Fin s → Fin 3 → ℂ) {L : PlaneForm}
    (hL : L.IsHomogeneous 1) (hnz : ∀ i, eval (v i) L ≠ 0)
    (hE : (E v L (n+1)).range ≤ (E v L n).range) :
    (E v L (n+2)).range ≤ (E v L (n+1)).range := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨h, hh⟩ := reduce_form v hL hnz hE (pointIdeal v) (fun g hg => point_mem (hmem g) hg) f
  refine ⟨h, ?_⟩
  funext i
  have he := vanish v _ hh i
  rw [map_sub, map_mul, sub_eq_zero] at he
  change eval (v i) h.val / eval (v i) L ^ (n+1) =
    eval (v i) f.val / eval (v i) L ^ (n+2)
  rw [he, pow_succ, mul_comm (eval (v i) L) (eval (v i) h.val)]
  exact (mul_div_mul_right _ _ (hnz i)).symm

lemma stable_top {s n : ℕ} (v : Fin s → Fin 3 → ℂ) {L : PlaneForm}
    (hL : L.IsHomogeneous 1) (hnz : ∀ i, eval (v i) L ≠ 0)
    (hv : ∀ i j, i ≠ j → ∀ c : ℂ, c • v i ≠ v j)
    (hE : (E v L (n+1)).range ≤ (E v L n).range) :
    (E v L n).range = ⊤ := by
  have hall (m : ℕ) (hm : n ≤ m) : (E v L (m+1)).range ≤ (E v L m).range := by
    induction m, hm using Nat.le_induction with
    | base => exact hE
    | succ m hm ih => exact reduce_eval v hL hnz ih
  have hdown (m : ℕ) (hm : n ≤ m) : (E v L m).range ≤ (E v L n).range := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hall m hm).trans ih
  have hup (m : ℕ) (hm : s-1 ≤ m) : (E v L (s-1)).range ≤ (E v L m).range := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (shift v hL hnz _)
  have ht := separates v hL hnz hv
  apply top_unique
  by_cases hm : n ≤ s-1
  · rw [← ht]
    exact hdown _ hm
  · rw [← ht]
    exact hup _ (by omega)

lemma generate {s k : ℕ} (v : Fin s → Fin 3 → ℂ) {L : PlaneForm}
    (hL : L.IsHomogeneous 1) (hnz : ∀ i, eval (v i) L ≠ 0)
    (ht : (E v L k).range = ⊤) : cut v (k+1) = pointIdeal v := by
  have htop (m : ℕ) (hm : k ≤ m) : (E v L m).range = ⊤ := by
    induction m, hm using Nat.le_induction with
    | base => exact ht
    | succ m hm ih =>
      apply top_unique
      rw [← ih]
      exact shift v hL hnz _
  have hall (m : ℕ) : ∀ f : H m, (∀ i, eval (v i) f.val = 0) → f.val ∈ cut v (k+1) := by
    induction m with
    | zero => intro f hf; exact cut_mem (hmem f) hf (by omega)
    | succ m ih =>
      intro f hf
      by_cases hm : m+1 ≤ k+1
      · exact cut_mem (hmem f) hf hm
      cases m with
      | zero => omega
      | succ n =>
        have he : (E v L (n+1)).range ≤ (E v L n).range := by
          rw [htop n (by omega)]
          exact le_top
        obtain ⟨h, hh⟩ := reduce_form v hL hnz he (cut v (k+1)) ih f
        have hv (i : Fin s) : eval (v i) h.val = 0 := by
          have hz := vanish v _ (cut_le v hh) i
          rw [map_sub, map_mul, hf i, zero_sub, neg_eq_zero] at hz
          exact (mul_eq_zero.mp hz).resolve_left (hnz i)
        have hmul := (cut v (k+1)).mul_mem_left L (ih h hv)
        have hadd := (cut v (k+1)).add_mem hh hmul
        rwa [sub_add_cancel] at hadd
  apply le_antisymm (cut_le v)
  apply Ideal.span_le.mpr
  intro f hf
  exact hall f.totalDegree ⟨f, hf.1⟩ hf.2

lemma upper {s d : ℕ} (v : Fin s → Fin 3 → ℂ) (hd : 0 < d)
    (hs : (d+1).choose 2 ≤ s)
    (hv : ∀ i, v i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ c : ℂ, c • v i ≠ v j)
    (hinit : ∀ n < d, ∀ f : H n, (∀ i, eval (v i) f.val = 0) → f.val = 0) :
    cut v (s-d.choose 2) = pointIdeal v := by
  obtain ⟨L, hL, hnz⟩ := good_line v hv
  let r (n : ℕ) := Module.finrank ℂ ((E v L n).range)
  have hle (n : ℕ) : r n ≤ s := by
    simpa [r, Module.finrank_pi] using Submodule.finrank_le (E v L n).range
  have hstep (n : ℕ) (h : r n < s) : r n < r (n+1) := by
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne (shift v hL hnz n)
    intro he
    have ht := stable_top v hL hnz hp (le_of_eq he.symm)
    have hr : r n = s := by
      change Module.finrank ℂ ((E v L n).range) = s
      rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  have hinj : Function.Injective (E v L (d-1)) := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro f hf
    have hh : E v L (d-1) f = 0 := hf
    have hz : f.val = 0 := hinit (d-1) (by omega) f fun i => by
      have hi := congrFun hh i
      change eval (v i) f.val / eval (v i) L ^ (d-1) = 0 at hi
      exact (div_eq_zero_iff.mp hi).resolve_right (pow_ne_zero _ (hnz i))
    exact Subtype.ext hz
  have hr : r (d-1) = (d+1).choose 2 := by
    change Module.finrank ℂ ((E v L (d-1)).range) = _
    rw [LinearMap.finrank_range_of_inj hinj, rankH, show d-1+2 = d+1 by omega]
  have hg (j : ℕ) : min s ((d+1).choose 2 + j) ≤ r (d-1+j) := by
    induction j with
    | zero => simpa [hr, min_eq_right hs]
    | succ j ih =>
      change min s ((d+1).choose 2 + (j+1)) ≤ r (d-1+j+1)
      by_cases ht : r (d-1+j) < s
      · have hh := hstep _ ht
        omega
      · have hh := Submodule.finrank_mono (shift v hL hnz (d-1+j))
        change r (d-1+j) ≤ r (d-1+j+1) at hh
        omega
  have hc : (d+1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ]
    simp [add_comm]
  let n := s - d.choose 2 - 1
  have hh := hg (s-(d+1).choose 2)
  have he : d-1+(s-(d+1).choose 2) = n := by dsimp [n]; omega
  rw [he, Nat.add_sub_of_le hs, min_self] at hh
  have ht : (E v L n).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact le_antisymm (hle n) hh
  have hn : n+1 = s-d.choose 2 := by dsimp [n]; omega
  rw [← hn]
  exact generate v hL hnz ht


def pt (a b : ℕ) : Fin 3 → ℂ := ![1, (a : ℂ), (b : ℂ)]

noncomputable def ax (i : Fin 3) (a : ℕ) : PlaneForm := X i - C (a : ℂ) * X 0

lemma ax_h (i : Fin 3) (a : ℕ) : (ax i a).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ i).sub ((isHomogeneous_X ℂ 0).C_mul _)

@[simp] lemma ax_x (a b t : ℕ) : eval (pt a b) (ax 1 t) = (a : ℂ) - (t : ℂ) := by
  simp [pt, ax]

@[simp] lemma ax_y (a b t : ℕ) : eval (pt a b) (ax 2 t) = (b : ℂ) - (t : ℂ) := by
  simp [pt, ax]

noncomputable def diag (a : ℕ) : PlaneForm := X 1 + X 2 - C (a : ℂ) * X 0

lemma diag_h (a : ℕ) : (diag a).IsHomogeneous 1 :=
  ((isHomogeneous_X ℂ 1).add (isHomogeneous_X ℂ 2)).sub ((isHomogeneous_X ℂ 0).C_mul _)

@[simp] lemma diag_ev (a b t : ℕ) : eval (pt a b) (diag t) = ((a+b : ℕ) : ℂ) - (t : ℂ) := by
  simp [pt, diag]

def tri {n : ℕ} (q : T n) : Fin 3 → ℂ := pt q.1.val q.2.val

lemma tri_top (n : ℕ) : (E (@tri n) (X 0) n).range = ⊤ := by
  classical
  apply delta_onto _ _ (by intro i; simp [tri, pt])
  intro i
  let a := i.1.val
  let b := i.2.val
  let S := Finset.Icc (a+b+1) n
  let f : PlaneForm := (∏ t ∈ Finset.range a, ax 1 t) *
    (∏ t ∈ Finset.range b, ax 2 t) * (∏ t ∈ S, diag t)
  have hi : a+b ≤ n := by
    have := i.2.isLt
    dsimp [a, b]
    omega
  have hf : f.IsHomogeneous n := by
    have hh := ((hom_prod (Finset.range a) (ax 1) (fun _ _ => ax_h _ _)).mul
      (hom_prod (Finset.range b) (ax 2) (fun _ _ => ax_h _ _))).mul
      (hom_prod S diag (fun _ _ => diag_h _))
    simp only [Finset.card_range, S, Nat.card_Icc] at hh
    rwa [show a+b+(n+1-(a+b+1)) = n by omega] at hh
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · change eval (pt a b) f ≠ 0
    simp only [f, map_mul, map_prod, ax_x, ax_y, diag_ev]
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
      (Finset.prod_ne_zero_iff.mpr ?_)) (Finset.prod_ne_zero_iff.mpr ?_)
    · exact fun t ht => cast_sub_ne (by have := Finset.mem_range.mp ht; omega)
    · exact fun t ht => cast_sub_ne (by have := Finset.mem_range.mp ht; omega)
    · exact fun t ht => cast_sub_ne (by have := (Finset.mem_Icc.mp ht).1; omega)
  · intro j hj
    let x := j.1.val
    let y := j.2.val
    change eval (pt x y) f = 0
    simp only [f, map_mul, map_prod, ax_x, ax_y, diag_ev]
    by_cases hx : x < a
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hx) (sub_self ((x : ℕ) : ℂ)),
        zero_mul, zero_mul]
    by_cases hy : y < b
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hy) (sub_self ((y : ℕ) : ℂ)),
        mul_zero, zero_mul]
    have hne : a ≠ x ∨ b ≠ y := by
      by_contra! h
      apply hj
      apply exps_inj
      rw [show exps j = Finsupp.equivFunOnFinite.symm ![x,y,n-x-y] from rfl,
        show exps i = Finsupp.equivFunOnFinite.symm ![a,b,n-a-b] from rfl, h.1, h.2]
    have hh : x+y ∈ S := by
      have := j.2.isLt
      apply Finset.mem_Icc.mpr
      change a+b+1 ≤ x+y ∧ x+y ≤ n
      change y < n+1-x at this
      omega
    rw [Finset.prod_eq_zero hh (sub_self ((x+y : ℕ) : ℂ)), mul_zero]

lemma tri_inj (n : ℕ) : Function.Injective (E (@tri n) (X 0) n) := by
  rw [← LinearMap.ker_eq_bot]
  have h := LinearMap.finrank_range_add_finrank_ker (E (@tri n) (X 0) n)
  rw [tri_top, finrank_top, Module.finrank_pi, cardT, rankH] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

abbrev U (n : ℕ) := Σ a : Fin n, Fin (n-a.val)

lemma cardU (n : ℕ) : Fintype.card (U n) = (n+1).choose 2 := by
  cases n with
  | zero => simp [U, Fintype.card_sigma]
  | succ n => exact cardT n

abbrev G (n e : ℕ) := Fin e ⊕ U n

def gx {n e : ℕ} : G n e → ℕ
  | Sum.inl i => i.val
  | Sum.inr i => i.1.val

def gy {n e : ℕ} : G n e → ℕ
  | Sum.inl _ => 0
  | Sum.inr i => i.2.val+1

lemma g_inj {n e : ℕ} {i j : G n e} (hx : gx i = gx j) (hy : gy i = gy j) : i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Fin.ext hx)
    | inr j => simp [gy] at hy
  | inr i =>
    cases j with
    | inl j => simp [gy] at hy
    | inr j =>
      apply congrArg Sum.inr
      obtain ⟨a,b⟩ := i
      obtain ⟨c,d⟩ := j
      have he : a = c := Fin.ext hx
      subst c
      have hf : b = d := Fin.ext (Nat.succ.inj hy)
      subst d
      rfl

lemma g_tri {n e : ℕ} (he : n+1 ≤ e) (j : T n) :
    ∃ i : G n e, gx i = j.1.val ∧ gy i = j.2.val := by
  have ha := j.1.isLt
  have hb := j.2.isLt
  by_cases hz : j.2.val = 0
  · exact ⟨Sum.inl ⟨j.1.val, by omega⟩, rfl, hz.symm⟩
  · refine ⟨Sum.inr ⟨⟨j.1.val, by omega⟩, ⟨j.2.val-1, by dsimp; omega⟩⟩, rfl, ?_⟩
    change j.2.val-1+1 = j.2.val
    omega

lemma gx_lt {n e : ℕ} (he : n+1 ≤ e) (i : G n e) : gx i < e := by
  cases i with
  | inl j => exact j.isLt
  | inr j => exact lt_of_lt_of_le j.1.isLt (by omega)

lemma gy_lt {n e : ℕ} (i : G n e) : gy i < n+1 := by
  cases i with
  | inl j => simp [gy]
  | inr j =>
    have := j.2.isLt
    change j.2.val+1 < n+1
    omega

noncomputable def row {n e : ℕ} (i : Fin e) : G n e := Sum.inl i

noncomputable def prodax (i : Fin 3) (k : ℕ) : PlaneForm :=
  ∏ a ∈ Finset.range k, ax i a

lemma prodax_h (i : Fin 3) (k : ℕ) : (prodax i k).IsHomogeneous k := by
  simpa only [prodax, Finset.card_range] using hom_prod (Finset.range k) (ax i) (fun _ _ => ax_h _ _)

lemma prodax_y_ne (k : ℕ) : eval (pt 0 k) (prodax 2 k) ≠ 0 := by
  simp only [prodax, map_prod, ax_y]
  exact Finset.prod_ne_zero_iff.mpr (fun t ht => cast_sub_ne (by have := Finset.mem_range.mp ht; omega))

lemma prodax_x_ne (k : ℕ) : eval (pt k 0) (prodax 1 k) ≠ 0 := by
  simp only [prodax, map_prod, ax_x]
  exact Finset.prod_ne_zero_iff.mpr (fun t ht => cast_sub_ne (by have := Finset.mem_range.mp ht; omega))

noncomputable def lc : Fin 3 → Polynomial ℂ :=
  ![1, Polynomial.X, 0]

noncomputable def line : PlaneForm →+* Polynomial ℂ := eval₂Hom Polynomial.C lc

lemma line_eval (t : ℕ) (f : PlaneForm) : Polynomial.eval (t : ℂ) (line f) = eval (pt t 0) f := by
  change ((Polynomial.evalRingHom (t : ℂ)).comp line) f = _
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro z; simp [line]
  · intro j; fin_cases j <;> simp [line, lc, pt]

lemma line_degree {f : PlaneForm} {n : ℕ} (hf : f.IsHomogeneous n) :
    (line f).natDegree ≤ n := by
  classical
  have hm (a : Fin 3 →₀ ℕ) (ha : a ∈ f.support) :
      (line (monomial a (coeff a f))).natDegree ≤ n := by
    have hd : a.degree = n := by
      by_contra hh
      exact (mem_support_iff.mp ha) (hf.coeff_eq_zero hh)
    rw [deg3] at hd
    rw [line, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    simp only [lc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul]
    change (Polynomial.C (coeff a f) * (Polynomial.X ^ a 1 * (0 : Polynomial ℂ) ^ a 2)).natDegree ≤ n
    by_cases hz : a 2 = 0
    · rw [hz, pow_zero, mul_one]
      calc
        _ ≤ (Polynomial.C (coeff a f)).natDegree + (Polynomial.X ^ a 1 : Polynomial ℂ).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ n := by simp [Polynomial.natDegree_X_pow]; omega
    · simp [zero_pow hz]
  have hs (S : Finset (Fin 3 →₀ ℕ)) (hS : S ⊆ f.support) :
      (line (∑ a ∈ S, monomial a (coeff a f))).natDegree ≤ n := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, map_add]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (hm a (hS (by simp))) (ih (fun b hb => hS (by simp [hb]))))
  have hh := hs f.support (fun _ h => h)
  rwa [← as_sum f] at hh


lemma sharp (s n : ℕ) (hs : (n+2).choose 2 ≤ s) :
    realizes s (n+1) (s-(n+1).choose 2) := by
  classical
  let e := s-(n+1).choose 2
  have hc : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
    rw [show n+2 = (n+1).succ by omega, Nat.choose_succ_succ]
    simp [add_comm]
  have he : n+1 ≤ e := by dsimp [e]; omega
  have hcard : Fintype.card (G n e) = s := by
    rw [Fintype.card_sum, Fintype.card_fin, cardU]
    dsimp [e]
    omega
  let B : G n e ≃ Fin s := Fintype.equivFinOfCardEq hcard
  let v : Fin s → Fin 3 → ℂ := fun i => pt (gx (B.symm i)) (gy (B.symm i))
  have hv : ∀ i, v i ≠ 0 := by
    intro i hi
    have hh := congrFun hi (0 : Fin 3)
    simpa [v, pt] using hh
  have hp : ∀ i j, i ≠ j → ∀ c : ℂ, c • v i ≠ v j := by
    intro i j hij c h
    have h0 := congrFun h (0 : Fin 3)
    have h1 := congrFun h (1 : Fin 3)
    have h2 := congrFun h (2 : Fin 3)
    have hc : c = 1 := by simpa [v, pt] using h0
    subst c
    apply hij
    apply B.symm.injective
    apply g_inj
    · exact Nat.cast_injective (by simpa [v, pt] using h1 : (gx (B.symm i) : ℂ) = (gx (B.symm j) : ℂ))
    · exact Nat.cast_injective (by simpa [v, pt] using h2 : (gy (B.symm i) : ℂ) = (gy (B.symm j) : ℂ))
  have hinit (k : ℕ) (hk : k < n+1) (f : H k) (hf : ∀ i, eval (v i) f.val = 0) :
      f.val = 0 := by
    let p : H n := ⟨f.val * X 0 ^ (n-k), by
      have hh := (hmem f).mul ((isHomogeneous_X ℂ 0).pow (n-k))
      rw [one_mul, show k+(n-k) = n by omega] at hh
      exact hh⟩
    have htri : E (@tri n) (X 0) n p = E (@tri n) (X 0) n 0 := by
      rw [map_zero]
      funext j
      obtain ⟨i, hx, hy⟩ := g_tri he j
      have hh : v (B i) = tri j := by simp [v, tri, hx, hy]
      have h := hf (B i)
      rw [hh] at h
      change eval (tri j) (f.val * X 0 ^ (n-k)) / _ = 0
      rw [map_mul, h, zero_mul, zero_div]
    have hz : p = 0 := tri_inj n htri
    have hzero : f.val * X 0 ^ (n-k) = 0 := congrArg Subtype.val hz
    have hx : (X 0 : PlaneForm) ≠ 0 := by
      intro hx
      have hh := congrArg (eval (pt 0 0)) hx
      simpa [pt] using hh
    exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ hx)
  have hyvan (i : Fin s) : eval (v i) (prodax 2 (n+1)) = 0 := by
    simp only [v, prodax, map_prod, ax_y]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (gy_lt (B.symm i))) (sub_self _)
  have hyne : prodax 2 (n+1) ≠ 0 := by
    intro hz
    apply prodax_y_ne (n+1)
    rw [hz, map_zero]
  have hxvan (i : Fin s) : eval (v i) (prodax 1 e) = 0 := by
    simp only [v, prodax, map_prod, ax_x]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (gx_lt he (B.symm i))) (sub_self _)
  have hlin : line (prodax 1 e) ≠ 0 := by
    intro h
    apply prodax_x_ne e
    rw [← line_eval, h, Polynomial.eval_zero]
  refine ⟨v, hv, hp, ⟨⟨prodax 2 (n+1), point_mem (prodax_h _ _) hyvan, hyne, prodax_h _ _⟩, ?_⟩,
    ⟨upper v (by omega) hs hv hp hinit, ?_⟩⟩
  · intro k hk
    obtain ⟨f, hf, hn, hd⟩ := hk
    by_contra! h
    exact hn (hinit k h ⟨f, hd⟩ (vanish v f hf))
  · intro k hk
    by_contra! h
    have hz : cut v k ≤ RingHom.ker line := by
      apply Ideal.span_le.mpr
      intro f hf
      change line f = 0
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun i : Fin e => (i.val : ℂ))
      · intro i j hij
        exact Fin.ext (Nat.cast_injective hij)
      · intro i
        rw [line_eval]
        have hh := vanish v f hf.1 (B (Sum.inl i))
        simpa [v, gx, gy] using hh
      · rw [Fintype.card_fin]
        exact ((line_degree hf.2.1).trans hf.2.2).trans_lt h
    have hm : prodax 1 e ∈ cut v k := by
      rw [show cut v k = pointIdeal v from hk]
      exact point_mem (prodax_h _ _) hxvan
    exact hlin (hz hm)

end PlanePoints

theorem OMA.solution : type_of% @OMA.S_mo_247354.main := by
  classical
  intro s d hd hs
  constructor
  · cases d with
    | zero => omega
    | succ n => exact PlanePoints.sharp s n hs
  · intro e he
    obtain ⟨v, hv, hp, hinit, hgen⟩ := he
    apply hgen.2
    apply PlanePoints.upper v hd hs hv hp
    intro k hk f hf
    by_contra h
    have hm : k ∈ {k : ℕ | ∃ f : PlaneForm, f ∈ pointIdeal v ∧ f ≠ 0 ∧ f.IsHomogeneous k} :=
      ⟨f.val, PlanePoints.point_mem (PlanePoints.hmem f) hf, h, PlanePoints.hmem f⟩
    exact (Nat.not_le_of_lt hk) (hinit.2 hm)
