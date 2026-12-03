import OMAStatements.S_arxiv_2012_01958

namespace OMA.X_arxiv_2012_01958

open OMA.S_arxiv_2012_01958 MvPolynomial

def weight {ι : Type*} [Fintype ι] (w : ι → ℕ) (s : ι →₀ ℕ) : ℕ :=
  ∑ i, w i * s i

lemma diag_monomial {k : Type} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (s : Fin (n + 1) →₀ ℕ) (c : k) :
    diagAct e w (monomial s c) = monomial s (c * e ^ weight w s) := by
  classical
  calc
    _ = C c * ∏ i, (C (e ^ (w i * s i)) * X i ^ s i) := by
      rw [diagAct, aeval_monomial, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_pow, ← map_pow, ← pow_mul]
    _ = C (c * e ^ weight w s) * ∏ i, X i ^ s i := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, map_mul]
      rw [mul_assoc]
      rfl
    _ = _ := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma diag_coeff {k : Type} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) (s : Fin (n + 1) →₀ ℕ) :
    coeff s (diagAct e w p) = coeff s p * e ^ weight w s := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial t c =>
    by_cases h : s = t
    · subst t
      simp [diag_monomial]
    · simp [diag_monomial, coeff_monomial, Ne.symm h]
  | add p q hp hq => simp [hp, hq, add_mul]

lemma weight_multiset {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    (s : Multiset ι) : weight w s.toFinsupp = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons i s ih =>
    rw [show i ::ₘ s = {i} + s by simp, map_add, Multiset.map_add, Multiset.sum_add,
      ← ih]
    simp [weight, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, Finsupp.single_apply,
      mul_ite]

lemma degree_multiset {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Multiset ι) :
    (∑ i, s.toFinsupp i) = s.card := by
  rw [← Multiset.toFinsupp_sum_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

def generators {k : Type} [Field k] {n : ℕ} (e : k) (d : ℕ) (w : Fin (n + 1) → ℕ) :
    Set (MvPolynomial (Fin (n + 1)) k) :=
  {m | ∃ s : Fin (n + 1) →₀ ℕ, m = monomial s 1 ∧ ∑ i, s i = d ∧
    diagAct e w m = m}

lemma multiset_monomial_mem {k : Type} [Field k] {n d : ℕ} (e : k)
    (w : Fin (n + 1) → ℕ) (hd : 0 < d) (he : IsPrimitiveRoot e d) (s : Multiset (Fin (n + 1)))
    (hcard : d ∣ s.card) (hweight : d ∣ (s.map w).sum) :
    monomial s.toFinsupp (1 : k) ∈ Algebra.adjoin k (generators e d w) := by
  classical
  have atDegree (t : Multiset (Fin (n + 1))) (ht : t.card = d) (hw : d ∣ (t.map w).sum) :
      monomial t.toFinsupp (1 : k) ∈ Algebra.adjoin k (generators e d w) := by
    apply Algebra.subset_adjoin
    refine ⟨t.toFinsupp, rfl, (degree_multiset t).trans ht, ?_⟩
    rw [diag_monomial, weight_multiset, (he.pow_eq_one_iff_dvd _).mpr hw, mul_one]
  have aux (m : ℕ) : ∀ t : Multiset (Fin (n + 1)), t.card = m → d ∣ t.card →
      d ∣ (t.map w).sum → monomial t.toFinsupp (1 : k) ∈ Algebra.adjoin k (generators e d w) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t ht hc hw
      by_cases hm : m = 0
      · rw [Multiset.card_eq_zero.mp (ht.trans hm)]
        simpa using (Algebra.adjoin k (generators e d w)).one_mem
      by_cases hm' : m = d
      · exact atDegree t (ht.trans hm') hw
      have hlarge : 2 * d - 1 ≤ t.toEnumFinset.card := by
        have hmD : d ∣ m := ht ▸ hc
        obtain ⟨a, ha⟩ := hmD
        have ha₂ : 2 ≤ a := by
          by_contra! h
          interval_cases a <;> simp_all
        have hh := Nat.mul_le_mul_left d ha₂
        simpa [ht, ha, mul_comm] using (by omega : 2 * d - 1 ≤ m)
      obtain ⟨F, hF, hFc, hFs⟩ :=
        Int.erdos_ginzburg_ziv (s := t.toEnumFinset) (fun i => (w i.1 : ℤ)) hlarge
      let u := F.val.map Prod.fst
      have hu : u ≤ t := Multiset.map_fst_le_of_subset_toEnumFinset hF
      have huc : u.card = d := by simpa [u] using hFc
      have huw : d ∣ (u.map w).sum := by
        have hn : d ∣ ∑ i ∈ F, w i.1 := by exact_mod_cast hFs
        change d ∣ (F.val.map (fun i => w i.1)).sum at hn
        simpa [u, Multiset.map_map, Function.comp_def] using hn
      obtain ⟨v, hv⟩ := exists_add_of_le hu
      have hv_card : u.card + v.card = t.card := by simp [hv]
      have hv_weight : (u.map w).sum + (v.map w).sum = (t.map w).sum := by simp [hv]
      have hv_lt : v.card < m := by omega
      have hdu : d ∣ u.card := by rw [huc]
      have hvc : d ∣ v.card := (Nat.dvd_add_iff_right hdu).mpr (hv_card ▸ hc)
      have hvw : d ∣ (v.map w).sum := (Nat.dvd_add_iff_right huw).mpr (hv_weight ▸ hw)
      have ha := atDegree u huc huw
      have hb := ih _ hv_lt v rfl hvc hvw
      have hm := (Algebra.adjoin k (generators e d w)).mul_mem ha hb
      rw [monomial_mul, mul_one] at hm
      simpa only [hv, map_add] using hm
  exact aux s.card s rfl hcard hweight

end OMA.X_arxiv_2012_01958

open OMA.S_arxiv_2012_01958 OMA.X_arxiv_2012_01958 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main := by
  classical
  intro k _ n d e w hn hnd he _ _ _
  let A := Algebra.adjoin k (generators e d w)
  change _ = (A : Set (MvPolynomial (Fin (n + 1)) k))
  ext p
  constructor
  · rintro ⟨h₁, h₂⟩
    have hweight (u : Fin (n + 1) →₀ ℕ) (hu : u ∈ p.support)
        (a : Fin (n + 1) → ℕ) (ha : diagAct e a p = p) : d ∣ weight a u := by
      have hc := congrArg (coeff u) ha
      rw [diag_coeff] at hc
      apply (he.pow_eq_one_iff_dvd _).mp
      apply mul_left_cancel₀ (mem_support_iff.mp hu)
      simpa using hc
    rw [p.as_sum]
    apply A.sum_mem
    intro u hu
    let t := u.toMultiset
    have ht : t.toFinsupp = u := Finsupp.toMultiset_toFinsupp u
    have hc : d ∣ t.card := by
      have hz := hweight u hu (fun _ => 1) h₂
      simpa [← degree_multiset t, ht, weight] using hz
    have hw : d ∣ (t.map w).sum := by
      rw [← weight_multiset, ht]
      exact hweight u hu w h₁
    have hm := multiset_monomial_mem e w (by omega) he t hc hw
    rw [ht] at hm
    rw [← mul_one (coeff u p), ← C_mul_monomial]
    exact A.mul_mem (A.algebraMap_mem (coeff u p)) hm
  · intro hp
    let B := AlgHom.equalizer (diagAct e w) (AlgHom.id k _) ⊓
      AlgHom.equalizer (diagAct e (fun _ => 1)) (AlgHom.id k _)
    have hgen : generators e d w ⊆ (B : Set (MvPolynomial (Fin (n + 1)) k)) := by
      rintro q ⟨s, rfl, hs, hq⟩
      change diagAct e w (monomial s 1) = monomial s 1 ∧
        diagAct e (fun _ => 1) (monomial s 1) = monomial s 1
      refine ⟨hq, ?_⟩
      rw [diag_monomial, show weight (fun _ => 1) s = d by simpa [weight] using hs,
        he.pow_eq_one, mul_one]
    exact (Algebra.adjoin_le_iff.mpr hgen : A ≤ B) hp
