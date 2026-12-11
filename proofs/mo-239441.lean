import OMAStatements.S_mo_239441

open OMA.S_mo_239441
open MvPolynomial Finsupp

namespace OMA.P_mo_239441

variable {k : Type*} [Field k]

noncomputable def e (a b : ℕ) : Fin 2 →₀ ℕ := single 0 a + single 1 b

@[simp] lemma e0 (a b : ℕ) : e a b 0 = a := by simp [e]
@[simp] lemma e1 (a b : ℕ) : e a b 1 = b := by simp [e]
@[simp] lemma e_inj (a b c d : ℕ) : e a b = e c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun x : Fin 2 →₀ ℕ => x 0) h,
      by simpa using congrArg (fun x : Fin 2 →₀ ℕ => x 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl
@[simp] lemma e_zero : e 0 0 = 0 := by simp [e]

lemma transform (p : ChartPolynomial k) (a b : ℕ) :
    coeff (e (a+b) b) (eval₂ C ![X 0, X 0 * X 1] p) = coeff (e a b) p ∧
    coeff (e a (a+b)) (eval₂ C ![X 0 * X 1, X 1] p) = coeff (e a b) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp.1, hp.2, hq.1, hq.2]
  | monomial m r =>
    have h₁ : C r * X 0 ^ m 0 * (X 0 ^ m 1 * X 1 ^ m 1) =
        monomial (e (m 0 + m 1) (m 1)) r := by
      rw [monomial_fin_two, e0, e1, pow_add]; ring
    have h₂ : C r * (X 0 ^ m 0 * X 1 ^ m 0) * X 1 ^ m 1 =
        monomial (e (m 0) (m 0 + m 1)) r := by
      rw [monomial_fin_two, e0, e1, pow_add]; ring
    have ht₁ : eval₂ C ![X 0, X 0 * X 1] (monomial m r) = monomial (e (m 0 + m 1) (m 1)) r := by
      rw [monomial_fin_two m r]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow]
      exact h₁
    have ht₂ : eval₂ C ![X 0 * X 1, X 1] (monomial m r) = monomial (e (m 0) (m 0 + m 1)) r := by
      rw [monomial_fin_two m r]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow]
      exact h₂
    rw [ht₁,ht₂]
    simp only [coeff_monomial]
    have h₃ : m = e a b ↔ m 0 = a ∧ m 1 = b := by
      constructor
      · intro eq; simp [eq]
      · intro eq; ext j; fin_cases j <;> simp [eq.1, eq.2]
    simp only [e_inj, h₃]
    have h₄ : (m 0 + m 1 = a+b ∧ m 1 = b) ↔ (m 0 = a ∧ m 1 = b) := by omega
    have h₅ : (m 0 = a ∧ m 0 + m 1 = a+b) ↔ (m 0 = a ∧ m 1 = b) := by omega
    simp only [h₄,h₅, and_self]

def Good (n : ℕ) (p : ChartPolynomial k) : Prop :=
  coeff 0 p ≠ 0 ∨ ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ (a = 1 ∨ b = 1) ∧
    coeff (e a 0) p ≠ 0 ∧ coeff (e 0 b) p ≠ 0

lemma step {p q r : PencilChart k} {n : ℕ}
    (hp : Good n p.1) (hz : IsBasePoint p 0) (h : IsBlowupChartPair p q r) :
    0 < n ∧ ((Good (n-1) q.1 ∧ Good 0 r.1) ∨ (Good 0 q.1 ∧ Good (n-1) r.1)) := by
  have hz' : coeff 0 p.1 = 0 := by simpa [IsBasePoint, eval_zero, constantCoeff_eq] using hz.1
  obtain hp | ⟨a,b,ha,hb,hab,hpa,hpb⟩ := hp
  · contradiction
  have hq (a b : ℕ) (hb : b ≤ a+1) : coeff (e a b) q.1 = coeff (e (a+1-b) b) p.1 := by
    have hh : e (a+1-b+b) b = single 0 1 + e a b := by
      ext j; fin_cases j <;> simp <;> omega
    have heq : X 0 * q.1 = eval₂ C ![X 0, X 0 * X 1] p.1 := h.1
    rw [← (transform p.1 (a+1-b) b).1, hh, ← heq, coeff_X_mul]
  have hr (a b : ℕ) (ha : a ≤ b+1) : coeff (e a b) r.1 = coeff (e a (b+1-a)) p.1 := by
    have hh : e a (a+(b+1-a)) = single 1 1 + e a b := by
      ext j; fin_cases j <;> simp <;> omega
    have heq : X 1 * r.1 = eval₂ C ![X 0 * X 1, X 1] p.1 := h.2.2.1
    rw [← (transform p.1 a (b+1-a)).2, hh, ← heq, coeff_X_mul]
  by_cases h1 : coeff (e 1 0) p.1 = 0
  · have hb1 : b = 1 := by rcases hab with rfl | h; contradiction; exact h
    have ha1 : 1 < a := by
      by_contra! hh
      interval_cases a <;> simp_all
    refine ⟨by omega, Or.inl ⟨Or.inr ⟨a-1,1,by omega,by omega,Or.inr rfl,?_,?_⟩,
      Or.inl ?_⟩⟩
    · rw [hq _ _ (by omega), show a-1+1-0 = a from by omega]; exact hpa
    · rw [hq _ _ (by omega)]; simpa [hb1] using hpb
    · rw [← e_zero, hr _ _ (by omega)]; simpa [hb1] using hpb
  · refine ⟨by rcases hab with h|h <;> omega, Or.inr ⟨Or.inl ?_,?_⟩⟩
    · rw [← e_zero, hq _ _ (by omega)]; simpa using h1
    by_cases h2 : coeff (e 0 1) p.1 = 0
    · have hb2 : 1 < b := by
        by_contra! hh
        interval_cases b <;> simp_all
      refine Or.inr ⟨1,b-1,by omega,by omega,Or.inl rfl,?_,?_⟩
      · rw [hr _ _ (by omega)]; simpa using h1
      · rw [hr _ _ (by omega), show b-1+1-0 = b from by omega]; exact hpb
    · exact Or.inl (by rw [← e_zero, hr _ _ (by omega)]; simpa using h2)

noncomputable def cap (p : ChartPolynomial k) : ℕ := by
  classical
  exact if h : ∃ n, Good n p then Nat.find h else 0

lemma cap_le {p : ChartPolynomial k} {n : ℕ} (h : Good n p) : cap p ≤ n := by
  classical
  have hex : ∃ m, Good m p := ⟨n,h⟩
  simp only [cap, dif_pos hex]
  exact Nat.find_min' hex h

lemma cap_good {p : ChartPolynomial k} (h : ∃ n, Good n p) : Good (cap p) p := by
  classical
  simp only [cap, dif_pos h]
  exact Nat.find_spec h

lemma bound {n : ℕ} {charts : List (PencilChart k)} (h : ResolvesAtFixedPoints n charts) :
    (∀ c ∈ charts, ∃ m, Good m c.1) → n ≤ (charts.map (fun c => cap c.1)).sum := by
  induction h with
  | done => intro; exact Nat.zero_le _
  | @blowup n before after chart first second hz hp hr ih =>
    intro H
    have hh := H chart (by simp)
    obtain ⟨hn, h⟩ := step (cap_good hh) hz hp
    have hh' : cap first.1 + cap second.1 ≤ cap chart.1 - 1 := by
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> have := cap_le h₁ <;> have := cap_le h₂ <;> omega
    have H' : ∀ c ∈ before ++ first :: second :: after, ∃ m, Good m c.1 := by
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hmem | rfl | rfl | hmem
      · exact H c (by simp [hmem])
      · rcases h with h|h <;> exact ⟨_, h.1⟩
      · rcases h with h|h <;> exact ⟨_, h.2⟩
      · exact H c (by simp [hmem])
    specialize ih H'
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    omega

lemma cyclic (m : Fin 3 →₀ ℕ) (i : Fin 3) :
    m i + m (i+1) + m (i+2) = m.degree := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  fin_cases i
  · change m 0 + m 1 + m 2 = _; omega
  · change m 1 + m 2 + m 0 = _; omega
  · change m 2 + m 0 + m 1 = _; omega

lemma degsum {f : CubicPolynomial k} {n : ℕ} (hf : f.IsHomogeneous n)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ f.support) (i : Fin 3) :
    m i + m (i+1) + m (i+2) = n := by
  rw [cyclic, Finsupp.degree_apply]
  exact (hf.degree_eq_sum_deg_support hm).symm

lemma dehom_monomial (i : Fin 3) (m : Fin 3 →₀ ℕ) (r : k) :
    dehomogenize i (monomial m r) = monomial (e (m (i+1)) (m (i+2))) r := by
  rw [dehomogenize, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, monomial_fin_two, e0, e1]
  fin_cases i <;> simp (disch := decide) <;> ring

lemma coeff_dehom {f : CubicPolynomial k} {n : ℕ} (hf : f.IsHomogeneous n)
    (i : Fin 3) (m : Fin 3 →₀ ℕ) (hm : m.degree = n) :
    coeff (e (m (i+1)) (m (i+2))) (dehomogenize i f) = coeff m f := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  unfold dehomogenize
  rw [eval₂_sum]
  change coeff _ (∑ d ∈ f.support, dehomogenize i (monomial d (coeff d f))) = _
  rw [coeff_sum]
  simp only [dehom_monomial, coeff_monomial, e_inj]
  conv_rhs => rw [← f.support_sum_monomial_coeff, coeff_sum]
  simp only [coeff_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  have hsum := degsum hf hd i
  have hsum' : m i + m (i+1) + m (i+2) = n := (cyclic m i).trans hm
  have hh : d (i+1) = m (i+1) ∧ d (i+2) = m (i+2) ↔ d = m := by
    constructor
    · rintro ⟨h₁,h₂⟩
      have hh : d i = m i := by omega
      ext j
      fin_cases i <;> fin_cases j <;> first | exact hh | exact h₁ | exact h₂
    · rintro rfl; simp
  simp only [hh]

lemma pure {f : CubicPolynomial k} {n : ℕ} (hf : f.IsHomogeneous n) (i : Fin 3) :
    coeff 0 (dehomogenize i f) = coeff (single i n) f := by
  have h := coeff_dehom hf i (single i n) (by simp [Finsupp.degree_single])
  fin_cases i <;> simpa using h

lemma vertex {f : CubicPolynomial k} {n : ℕ} (hf : f.IsHomogeneous n) (i : Fin 3) :
    eval (fun j => if j = i then 1 else 0) f = coeff (single i n) f := by
  rw [← pure hf i, ← constantCoeff_eq, ← eval_zero]
  unfold dehomogenize
  rw [eval_eval₂]
  have hfun : (fun j : Fin 3 => eval (0 : Fin 2 → k)
      (if j = i then 1 else if j = i+1 then X 0 else X 1)) =
      (fun j : Fin 3 => if j = i then 1 else 0) := by
    funext j
    split_ifs <;> simp
  rw [hfun]
  have hcomp : (eval (0 : Fin 2 → k)).comp (C : k →+* ChartPolynomial k) = RingHom.id k := by
    ext x
    simp
  rw [hcomp]
  rfl

lemma axis {f : CubicPolynomial k} (hf : f.IsHomogeneous 3) (hi : Irreducible f) (j : Fin 3) :
    ∃ m ∈ f.support, m j = 0 := by
  classical
  by_contra! hh
  have hd : X j ∣ f := by
    rw [← f.support_sum_monomial_coeff]
    exact Finset.dvd_sum fun m hm => (X_dvd_monomial.mpr (Or.inr (hh m hm)))
  obtain ⟨q,hq⟩ := hd
  have hu : IsUnit q := (hi.isUnit_or_isUnit hq).resolve_left (by
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced]; simp)
  have hdeg := hf.totalDegree hi.ne_zero
  rw [hq, totalDegree_mul_of_isDomain (X_ne_zero _) hu.ne_zero,
    totalDegree_X, (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2] at hdeg
  omega

lemma initial {f : CubicPolynomial k} (hf : SmoothCubic f) (i : Fin 3) :
    Good 3 (dehomogenize i f) ∧
    ((∀ j : Fin 3, coeff (single j 3) f = 0) → Good 2 (dehomogenize i f)) := by
  classical
  by_cases hz : coeff 0 (dehomogenize i f) = 0
  · have hp : coeff (single i 3) f = 0 := (pure hf.1 i).symm.trans hz
    let p : Fin 3 → k := fun j => if j = i then 1 else 0
    have hp0 : p ≠ 0 := by intro h; have := congrFun h i; simp [p] at this
    obtain ⟨j,hj⟩ := hf.2.2 p hp0 (by rw [show eval p f = coeff (single i 3) f from vertex hf.1 i]; exact hp)
    have hj' := vertex (hf.1.pderiv (i := j)) i
    rw [show eval p (pderiv j f) = coeff (single i 2) (pderiv j f) from hj', coeff_pderiv] at hj
    have hlin : coeff (e 1 0) (dehomogenize i f) ≠ 0 ∨
        coeff (e 0 1) (dehomogenize i f) ≠ 0 := by
      have hx := coeff_dehom hf.1 i (single i 2 + single j 1) (by simp [Finsupp.degree_single])
      fin_cases i <;> fin_cases j <;> simp at hx hj hp ⊢ <;> aesop
    obtain ⟨m,hm,hma⟩ := axis hf.1 hf.2.1 (i+2)
    obtain ⟨l,hl,hlb⟩ := axis hf.1 hf.2.1 (i+1)
    have hmdeg : m.degree = 3 := by rw [Finsupp.degree_apply]; exact (hf.1.degree_eq_sum_deg_support hm).symm
    have hldeg : l.degree = 3 := by rw [Finsupp.degree_apply]; exact (hf.1.degree_eq_sum_deg_support hl).symm
    have hm' := coeff_dehom hf.1 i m hmdeg
    have hl' := coeff_dehom hf.1 i l hldeg
    rw [hma] at hm'
    rw [hlb] at hl'
    have hma' := degsum hf.1 hm i
    have hlb' := degsum hf.1 hl i
    have hh (N : ℕ) (hN : 1 ≤ N) (ha : m (i+1) ≤ N) (hb : l (i+2) ≤ N) :
        Good N (dehomogenize i f) := by
      rcases hlin with h|h
      · exact Or.inr ⟨1, l (i+2), hN, hb, Or.inl rfl, h, hl'.trans_ne (MvPolynomial.mem_support_iff.mp hl)⟩
      · exact Or.inr ⟨m (i+1), 1, ha, hN, Or.inr rfl, hm'.trans_ne (MvPolynomial.mem_support_iff.mp hm), h⟩
    refine ⟨hh 3 (by decide) (by omega) (by omega), fun H => hh 2 (by decide) ?_ ?_⟩
    · by_contra! h
      have heq : m = single (i+1) 3 := by
        ext j
        fin_cases i <;> fin_cases j <;> simp at hma hma' h ⊢ <;> omega
      exact (MvPolynomial.mem_support_iff.mp hm) (by rw [heq]; exact H _)
    · by_contra! h
      have heq : l = single (i+2) 3 := by
        ext j
        fin_cases i <;> fin_cases j <;> simp at hlb hlb' h ⊢ <;> omega
      exact (MvPolynomial.mem_support_iff.mp hl) (by rw [heq]; exact H _)
  · exact ⟨Or.inl hz, fun _ => Or.inl hz⟩

end OMA.P_mo_239441

open OMA.P_mo_239441

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239441.main) := by
  classical
  rintro ⟨K,_,_,f,g,hf,_,_,hr⟩
  have h := bound hr (by
    intro c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨i,rfl⟩ := hc
    exact ⟨3,(initial hf i).1⟩)
  simp only [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_three] at h
  dsimp only [Function.comp_apply] at h
  have h0 := cap_le (initial hf 0).1
  have h1 := cap_le (initial hf 1).1
  have h2 := cap_le (initial hf 2).1
  by_cases H : ∀ j : Fin 3, coeff (single j 3) f = 0
  · have := cap_le ((initial hf 0).2 H)
    omega
  · push_neg at H
    obtain ⟨j,hj⟩ := H
    have h' := cap_le (n := 0) (p := dehomogenize j f) (Or.inl (by rwa [pure hf.1]))
    fin_cases j
    · change cap (dehomogenize 0 f) ≤ 0 at h'; omega
    · change cap (dehomogenize 1 f) ≤ 0 at h'; omega
    · change cap (dehomogenize 2 f) ≤ 0 at h'; omega
