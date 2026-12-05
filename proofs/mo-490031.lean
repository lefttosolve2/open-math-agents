import OMAStatements.S_mo_490031

open MvPowerSeries

namespace OMA.Cex

noncomputable section

abbrev A := MvPowerSeries (Fin 4) ℂ

def q : A := X 0 * X 3 - X 1 * X 2
def c1 : A := X 1 ^ 3 - X 0 ^ 2 * X 2
def c2 : A := X 2 ^ 3 - X 1 * X 3 ^ 2
def c3 : A := X 0 * X 2 ^ 2 - X 1 ^ 2 * X 3

def gens : Fin 4 → A
  | 0 => q
  | 1 => c1
  | 2 => c2
  | 3 => c3

def P : Ideal A := Ideal.span (Set.range gens)
def I : Ideal A := Ideal.span {q, c1, c2}

def M (i j k l : ℕ) : A := X 0 ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ l

def Std (i j k l : ℕ) : Prop :=
  (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) ∨ (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0 ∧ l = 0)

lemma memP {x : A} (t : Fin 4) (r : A) (h : x = r * gens t) : x ∈ P :=
  h ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

lemma memP0 {x : A} (h : x = 0) : x ∈ P := h ▸ P.zero_mem

lemma step0 (i j k l : ℕ) (h : Std i j k l) : ∃ i' j' k' l', Std i' j' k' l' ∧
    4*i'+3*j'+k' = 4*i+3*j+k+4 ∧ j'+3*k'+4*l' = j+3*k+4*l ∧
    X 0 * M i j k l - M i' j' k' l' ∈ P :=
  ⟨i+1, j, k, l, h, by omega, by omega, memP0 (by simp only [M]; ring)⟩

lemma step3 (i j k l : ℕ) (h : Std i j k l) : ∃ i' j' k' l', Std i' j' k' l' ∧
    4*i'+3*j'+k' = 4*i+3*j+k ∧ j'+3*k'+4*l' = j+3*k+4*l+4 ∧
    X 3 * M i j k l - M i' j' k' l' ∈ P := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨i, 0, 0, l+1, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · exact ⟨i, 1, 0, l+1, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · exact ⟨i, 0, 1, l+1, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · exact ⟨i, 0, 2, l+1, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · exact ⟨i+1, 0, 2, 0, by simp [Std], by omega, by omega,
      memP 3 (-(X 0 ^ i)) (by simp only [M, gens, c3]; ring)⟩

lemma step1 (i j k l : ℕ) (h : Std i j k l) : ∃ i' j' k' l', Std i' j' k' l' ∧
    4*i'+3*j'+k' = 4*i+3*j+k+3 ∧ j'+3*k'+4*l' = j+3*k+4*l+1 ∧
    X 1 * M i j k l - M i' j' k' l' ∈ P := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨i, 1, 0, l, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · rcases l with _ | l
    · exact ⟨i, 2, 0, 0, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
    · exact ⟨i+1, 0, 2, l, by simp [Std], by omega, by omega,
        memP 3 (-(X 0 ^ i * X 3 ^ l)) (by simp only [M, gens, c3]; ring)⟩
  · exact ⟨i+1, 0, 0, l+1, by simp [Std], by omega, by omega,
      memP 0 (-(X 0 ^ i * X 3 ^ l)) (by simp only [M, gens, q]; ring)⟩
  · exact ⟨i+1, 0, 1, l+1, by simp [Std], by omega, by omega,
      memP 0 (-(X 0 ^ i * X 2 * X 3 ^ l)) (by simp only [M, gens, q]; ring)⟩
  · exact ⟨i+2, 0, 1, 0, by simp [Std], by omega, by omega,
      memP 1 (X 0 ^ i) (by simp only [M, gens, c1]; ring)⟩

lemma step2 (i j k l : ℕ) (h : Std i j k l) : ∃ i' j' k' l', Std i' j' k' l' ∧
    4*i'+3*j'+k' = 4*i+3*j+k+1 ∧ j'+3*k'+4*l' = j+3*k+4*l+3 ∧
    X 2 * M i j k l - M i' j' k' l' ∈ P := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨i, 0, 1, l, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · exact ⟨i+1, 0, 0, l+1, by simp [Std], by omega, by omega,
      memP 0 (-(X 0 ^ i * X 3 ^ l)) (by simp only [M, gens, q]; ring)⟩
  · exact ⟨i, 0, 2, l, by simp [Std], by omega, by omega, memP0 (by simp only [M]; ring)⟩
  · exact ⟨i, 1, 0, l+2, by simp [Std], by omega, by omega,
      memP 2 (X 0 ^ i * X 3 ^ l) (by simp only [M, gens, c2]; ring)⟩
  · exact ⟨i+1, 1, 0, 1, by simp [Std], by omega, by omega,
      memP 0 (-(X 0 ^ i * X 1)) (by simp only [M, gens, q]; ring)⟩

lemma red_aux (N : ℕ) : ∀ i j k l, i + j + k + l = N → ∃ i' j' k' l', Std i' j' k' l' ∧
    4*i'+3*j'+k' = 4*i+3*j+k ∧ j'+3*k'+4*l' = j+3*k+4*l ∧
    M i j k l - M i' j' k' l' ∈ P := by
  induction N with
  | zero =>
    intro i j k l h
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by omega
    exact ⟨0, 0, 0, 0, by simp [Std], rfl, rfl, by simp⟩
  | succ N ih =>
    intro i j k l h
    -- combine
    have comb : ∀ (t : A) (n m m' : A), n - m ∈ P → t * m - m' ∈ P → t * n - m' ∈ P := by
      intro t n m m' h1 h2
      have : t * n - m' = t * (n - m) + (t * m - m') := by ring
      rw [this]; exact P.add_mem (P.mul_mem_left _ h1) h2
    rcases Nat.eq_zero_or_pos l with hl | hl
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hl hk hj
          obtain ⟨i', j', k', l', hs, h1, h2, hm⟩ := ih (i-1) 0 0 0 (by omega)
          obtain ⟨i'', j'', k'', l'', hs', h1', h2', hm'⟩ := step0 i' j' k' l' hs
          refine ⟨i'', j'', k'', l'', hs', by omega, by omega, ?_⟩
          have e : M i 0 0 0 = X 0 * M (i-1) 0 0 0 := by
            obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i-1, by omega⟩
            simp only [M, Nat.add_sub_cancel]; ring
          rw [e]; exact comb _ _ _ _ hm hm'
        · subst hl hk
          obtain ⟨i', j', k', l', hs, h1, h2, hm⟩ := ih i (j-1) 0 0 (by omega)
          obtain ⟨i'', j'', k'', l'', hs', h1', h2', hm'⟩ := step1 i' j' k' l' hs
          refine ⟨i'', j'', k'', l'', hs', by omega, by omega, ?_⟩
          have e : M i j 0 0 = X 1 * M i (j-1) 0 0 := by
            obtain ⟨j, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j-1, by omega⟩
            simp only [M, Nat.add_sub_cancel]; ring
          rw [e]; exact comb _ _ _ _ hm hm'
      · subst hl
        obtain ⟨i', j', k', l', hs, h1, h2, hm⟩ := ih i j (k-1) 0 (by omega)
        obtain ⟨i'', j'', k'', l'', hs', h1', h2', hm'⟩ := step2 i' j' k' l' hs
        refine ⟨i'', j'', k'', l'', hs', by omega, by omega, ?_⟩
        have e : M i j k 0 = X 2 * M i j (k-1) 0 := by
          obtain ⟨k, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k-1, by omega⟩
          simp only [M, Nat.add_sub_cancel]; ring
        rw [e]; exact comb _ _ _ _ hm hm'
    · obtain ⟨i', j', k', l', hs, h1, h2, hm⟩ := ih i j k (l-1) (by omega)
      obtain ⟨i'', j'', k'', l'', hs', h1', h2', hm'⟩ := step3 i' j' k' l' hs
      refine ⟨i'', j'', k'', l'', hs', by omega, by omega, ?_⟩
      have e : M i j k l = X 3 * M i j k (l-1) := by
        obtain ⟨l, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l-1, by omega⟩
        simp only [M, Nat.add_sub_cancel]; ring
      rw [e]; exact comb _ _ _ _ hm hm'

lemma std_inj {i j k l i' j' k' l' : ℕ} (h : Std i j k l) (h' : Std i' j' k' l')
    (e1 : 4*i'+3*j'+k' = 4*i+3*j+k) (e2 : j'+3*k'+4*l' = j+3*k+4*l) :
    i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  unfold Std at h h'
  omega

lemma monomial_one_eq_M (n : Fin 4 →₀ ℕ) : (monomial n (1:ℂ) : A) = M (n 0) (n 1) (n 2) (n 3) := by
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]; rfl

def fin4 (i j k l : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j, k, l]

@[simp] lemma fin4_0 (i j k l : ℕ) : fin4 i j k l 0 = i := rfl
@[simp] lemma fin4_1 (i j k l : ℕ) : fin4 i j k l 1 = j := rfl
@[simp] lemma fin4_2 (i j k l : ℕ) : fin4 i j k l 2 = k := rfl
@[simp] lemma fin4_3 (i j k l : ℕ) : fin4 i j k l 3 = l := rfl

def StdF (n : Fin 4 →₀ ℕ) : Prop := Std (n 0) (n 1) (n 2) (n 3)

def wt (n : Fin 4 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (4 * n 0 + 3 * n 1 + n 2) + Finsupp.single 1 (n 1 + 3 * n 2 + 4 * n 3)

lemma wt_eq_iff (n m : Fin 4 →₀ ℕ) : wt n = wt m ↔
    (4 * n 0 + 3 * n 1 + n 2 = 4 * m 0 + 3 * m 1 + m 2 ∧
     n 1 + 3 * n 2 + 4 * n 3 = m 1 + 3 * m 2 + 4 * m 3) := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp [wt] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    simp only [wt, h0, h1]

lemma ext4 {n m : Fin 4 →₀ ℕ} (h0 : n 0 = m 0) (h1 : n 1 = m 1) (h2 : n 2 = m 2) (h3 : n 3 = m 3) :
    n = m := by
  ext t; fin_cases t <;> assumption

lemma degree4 (n : Fin 4 →₀ ℕ) : n.degree = n 0 + n 1 + n 2 + n 3 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]

lemma degree_of_wt {n m : Fin 4 →₀ ℕ} (h : wt n = wt m) : n.degree = m.degree := by
  rw [wt_eq_iff] at h; rw [degree4, degree4]; omega

lemma red (n : Fin 4 →₀ ℕ) : ∃ m, StdF m ∧ wt m = wt n ∧
    (monomial n (1:ℂ) : A) - monomial m 1 ∈ P := by
  obtain ⟨i, j, k, l, hs, h1, h2, hm⟩ := red_aux _ (n 0) (n 1) (n 2) (n 3) rfl
  refine ⟨fin4 i j k l, by simpa [StdF] using hs, ?_, ?_⟩
  · rw [wt_eq_iff]; simp; omega
  · rw [monomial_one_eq_M, monomial_one_eq_M]; simpa using hm

lemma stdF_inj {n m : Fin 4 →₀ ℕ} (hn : StdF n) (hm : StdF m) (h : wt n = wt m) : n = m := by
  rw [wt_eq_iff] at h
  obtain ⟨a, b, c, d⟩ := std_inj hm hn h.1 h.2
  exact ext4 a.symm b.symm c.symm d.symm

abbrev B := MvPowerSeries (Fin 2) ℂ

def sa : Fin 4 → B := ![X 0 ^ 4, X 0 ^ 3 * X 1, X 0 * X 1 ^ 3, X 1 ^ 4]

lemma hsa : HasSubst sa := by
  apply hasSubst_of_constantCoeff_zero
  intro s; fin_cases s <;> simp [sa]

def phi : A →ₐ[ℂ] B := substAlgHom hsa

lemma phi_X (s : Fin 4) : phi (X s) = sa s := by
  rw [phi, substAlgHom_apply]; exact subst_X hsa s

lemma prod_sa (d : Fin 4 →₀ ℕ) : d.prod (fun s e => sa s ^ e) = (monomial (wt d) (1:ℂ) : B) := by
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, monomial_one_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [sa, wt, Finsupp.add_apply, Finsupp.single_apply]
  simp
  ring

lemma coeff_phi (f : A) (v : Fin 2 →₀ ℕ) :
    coeff v (phi f) = ∑ᶠ d, if wt d = v then coeff d f else 0 := by
  rw [phi, substAlgHom_apply, coeff_subst hsa]
  apply finsum_congr
  intro d
  rw [prod_sa, coeff_monomial]
  by_cases h : wt d = v
  · simp [h]
  · simp [h, Ne.symm h]



lemma hc_eq (f : A) (e : ℕ) : homogeneousComponent e f =
    ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin 4)) e, (monomial n (coeff n f) : A) := by
  ext x
  rw [coeff_homogeneousComponent, map_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

lemma kerP_e (f : A) (hf : phi f = 0) (e : ℕ) : homogeneousComponent e f ∈ P := by
  choose m hm1 hm2 hm3 using red
  set S := Finset.finsuppAntidiag (Finset.univ : Finset (Fin 4)) e with hS
  have memS : ∀ d : Fin 4 →₀ ℕ, d ∈ S ↔ d.degree = e := by
    intro d; simp [hS, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have hR : ∑ n ∈ S, (monomial (m n) (coeff n f) : A) = 0 := by
    ext x
    rw [map_sum]
    simp only [coeff_monomial, map_zero]
    by_cases hx : StdF x ∧ x.degree = e
    · have key := congrArg (coeff (wt x)) hf
      rw [coeff_phi, map_zero] at key
      rw [finsum_eq_sum_of_support_subset (s := S) _ ?_] at key
      · refine Eq.trans ?_ key; apply Finset.sum_congr rfl; intro n hn
        have : (x = m n) ↔ (wt n = wt x) :=
          ⟨fun h => by rw [h, hm2 n], fun h => stdF_inj hx.1 (hm1 n) (by rw [hm2 n, h])⟩
        by_cases hh : wt n = wt x
        · rw [if_pos (this.mpr hh), if_pos hh]
        · rw [if_neg (fun h => hh (this.mp h)), if_neg hh]
      · intro d hd
        rw [Function.mem_support] at hd
        have hd' : wt d = wt x := by
          by_contra hc; exact hd (if_neg hc)
        rw [Finset.mem_coe, memS, degree_of_wt hd', hx.2]
    · apply Finset.sum_eq_zero; intro n hn
      rw [if_neg]; rintro rfl
      exact hx ⟨hm1 n, by rw [degree_of_wt (hm2 n), ← memS]; exact hn⟩
  have : homogeneousComponent e f =
      homogeneousComponent e f - ∑ n ∈ S, (monomial (m n) (coeff n f) : A) := by rw [hR, sub_zero]
  rw [this, hc_eq, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem; intro n _
  have : (monomial n (coeff n f) : A) - monomial (m n) (coeff n f) =
      C (coeff n f) * (monomial n 1 - monomial (m n) 1) := by
    rw [monomial_one_eq, monomial_one_eq, monomial_eq', monomial_eq']; ring
  rw [this]; exact Ideal.mul_mem_left _ _ (hm3 n)

lemma assemble (p G : A) (k : ℕ) (hp : ∀ y, coeff y p ≠ 0 → y.degree = k) (g : ℕ → A)
    (hG : ∀ z, coeff z G = coeff z (g (z.degree + k))) (x : Fin 4 →₀ ℕ) :
    coeff x (G * p) = coeff x (g x.degree * p) := by
  rw [coeff_mul, coeff_mul]; apply Finset.sum_congr rfl; rintro ⟨u, v⟩ huv
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  by_cases hv : coeff v p = 0
  · simp [hv]
  · have h1 := hp v hv
    have hd : x.degree = u.degree + v.degree := by
      rw [← huv, degree4, degree4, degree4]; simp only [Finsupp.add_apply]; ring
    rw [hG, hd, h1]

lemma coeff_ne_two {y n m : Fin 4 →₀ ℕ} (h : coeff y ((monomial n (1:ℂ) : A) - monomial m 1) ≠ 0) :
    y = n ∨ y = m := by
  rw [map_sub, coeff_monomial, coeff_monomial] at h
  by_cases h1 : y = n
  · exact Or.inl h1
  · by_cases h2 : y = m
    · exact Or.inr h2
    · simp [h1, h2] at h

def dg (t : Fin 4) : ℕ := if t = 0 then 2 else 3

lemma gens_eq (t : Fin 4) : ∃ n m : Fin 4 →₀ ℕ, n.degree = dg t ∧ m.degree = dg t ∧
    gens t = monomial n 1 - monomial m 1 := by
  fin_cases t
  · refine ⟨fin4 1 0 0 1, fin4 0 1 1 0, by simp [degree4, dg], by simp [degree4, dg], ?_⟩
    rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
    simp only [gens, q, M]; ring
  · refine ⟨fin4 0 3 0 0, fin4 2 0 1 0, by simp [degree4, dg], by simp [degree4, dg], ?_⟩
    rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
    simp only [gens, c1, M]; ring
  · refine ⟨fin4 0 0 3 0, fin4 0 1 0 2, by simp [degree4, dg], by simp [degree4, dg], ?_⟩
    rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
    simp only [gens, c2, M]; ring
  · refine ⟨fin4 1 0 2 0, fin4 0 2 0 1, by simp [degree4, dg], by simp [degree4, dg], ?_⟩
    rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
    simp only [gens, c3, M]; ring

lemma homog_gens (t : Fin 4) (y : Fin 4 →₀ ℕ) (h : coeff y (gens t) ≠ 0) : y.degree = dg t := by
  obtain ⟨n, m, hn, hm, he⟩ := gens_eq t
  rw [he] at h
  rcases coeff_ne_two h with rfl | rfl
  · exact hn
  · exact hm

lemma kerP (f : A) (hf : phi f = 0) : f ∈ P := by
  have hmem := fun e => (Ideal.mem_span_range_iff_exists_fun.mp (kerP_e f hf e))
  choose g hg using hmem
  rw [P, Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun t => ((fun z => coeff z (g (z.degree + dg t) t)) : MvPowerSeries (Fin 4) ℂ), ?_⟩
  ext x
  rw [map_sum]
  have h1 : coeff x f = coeff x (homogeneousComponent x.degree f) := by
    rw [coeff_homogeneousComponent]; simp
  rw [h1, ← hg x.degree, map_sum]
  apply Finset.sum_congr rfl; intro t _
  exact assemble (gens t) _ (dg t) (homog_gens t) (fun e => g e t) (fun z => rfl) x

lemma phi_gens (t : Fin 4) : phi (gens t) = 0 := by
  fin_cases t <;> simp [gens, q, c1, c2, c3, phi_X, sa] <;> ring

instance instDomB : IsDomain B := NoZeroDivisors.to_isDomain _

def K : Ideal A := RingHom.ker phi

lemma K_prime : K.IsPrime := RingHom.ker_isPrime _

lemma P_le_K : P ≤ K := Ideal.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact phi_gens t)

lemma K_le_P : K ≤ P := fun f hf => kerP f hf

lemma I_le_P : I ≤ P := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Ideal.subset_span ⟨0, rfl⟩
  · exact Ideal.subset_span ⟨1, rfl⟩
  · exact Ideal.subset_span ⟨2, rfl⟩

lemma memI {x : A} (u v w : A) (h : x = u * q + v * c1 + w * c2) : x ∈ I := by
  rw [h]
  refine I.add_mem (I.add_mem (I.mul_mem_left _ ?_) (I.mul_mem_left _ ?_)) (I.mul_mem_left _ ?_) <;>
    exact Ideal.subset_span (by simp)

lemma Xc3_0 : X 0 * c3 ∈ I := memI (-(X 1 ^ 2)) (-(X 2)) 0 (by simp only [q, c1, c2, c3]; ring)
lemma Xc3_1 : X 1 * c3 ∈ I := memI (-(X 0 * X 2)) (-(X 3)) 0 (by simp only [q, c1, c2, c3]; ring)
lemma Xc3_2 : X 2 * c3 ∈ I := memI (X 1 * X 3) 0 (X 0) (by simp only [q, c1, c2, c3]; ring)
lemma Xc3_3 : X 3 * c3 ∈ I := memI (X 2 ^ 2) 0 (X 1) (by simp only [q, c1, c2, c3]; ring)

lemma Xc3 (j : Fin 4) : X j * c3 ∈ I := by
  fin_cases j
  · exact Xc3_0
  · exact Xc3_1
  · exact Xc3_2
  · exact Xc3_3

lemma P_le_radI : P ≤ I.radical := by
  apply Ideal.span_le.mpr
  rintro _ ⟨t, rfl⟩
  fin_cases t
  · exact Ideal.le_radical (Ideal.subset_span (by simp [gens]))
  · exact Ideal.le_radical (Ideal.subset_span (by simp [gens]))
  · exact Ideal.le_radical (Ideal.subset_span (by simp [gens]))
  · refine ⟨2, ?_⟩
    have : gens 3 ^ 2 = X 2 ^ 2 * (X 0 * c3) - X 1 ^ 2 * (X 3 * c3) := by
      simp only [gens, c3]; ring
    simp only [Fin.reduceFinMk, Fin.isValue] at this ⊢
    rw [this]
    exact I.sub_mem (I.mul_mem_left _ (Xc3 0)) (I.mul_mem_left _ (Xc3 3))

lemma rad_eq : I.radical = K :=
  le_antisymm (K_prime.radical_le_iff.mpr (I_le_P.trans P_le_K)) (K_le_P.trans P_le_radI)

lemma P_decomp {x : A} (hx : x ∈ P) : ∃ i ∈ I, ∃ r, x = i + r * c3 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  rw [Fin.sum_univ_four] at hc
  refine ⟨c 0 * q + c 1 * c1 + c 2 * c2, memI _ _ _ rfl, c 3, ?_⟩
  rw [← hc]; rfl

lemma mem_m (y : A) : y ∈ IsLocalRing.maximalIdeal A ↔ constantCoeff y = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    not_not]

open Classical in
def Rs (S : Finset (Fin 4)) (y : A) : A := fun n => if ∀ j ∈ S, n j = 0 then coeff n y else 0

lemma coeff_Rs (S : Finset (Fin 4)) (y : A) (n : Fin 4 →₀ ℕ) :
    coeff n (Rs S y) = if ∀ j ∈ S, n j = 0 then coeff n y else 0 := rfl

lemma Rs_step (S : Finset (Fin 4)) (i : Fin 4) (y : A) :
    Rs S y - Rs (insert i S) y ∈ Ideal.span (Set.range (X : Fin 4 → A)) := by
  have : (X i : A) ∣ Rs S y - Rs (insert i S) y := by
    rw [X_dvd_iff]
    intro m hm
    rw [map_sub, coeff_Rs, coeff_Rs]
    simp [hm]
  obtain ⟨w, hw⟩ := this
  rw [hw]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma span_X (y : A) (hy : constantCoeff y = 0) : y ∈ Ideal.span (Set.range (X : Fin 4 → A)) := by
  have h0 : Rs ∅ y = y := by ext n; rw [coeff_Rs]; simp
  have h4 : Rs (insert 3 (insert 2 (insert 1 (insert 0 ∅)))) y = 0 := by
    ext n; rw [coeff_Rs]
    split_ifs with h
    · have : n = 0 := by
        apply ext4 <;> simp_all
      rw [this, coeff_zero_eq_constantCoeff_apply, hy]; simp
    · simp
  have : y = (Rs ∅ y - Rs (insert 0 ∅) y) + (Rs (insert 0 ∅) y - Rs (insert 1 (insert 0 ∅)) y) +
      (Rs (insert 1 (insert 0 ∅)) y - Rs (insert 2 (insert 1 (insert 0 ∅))) y) +
      (Rs (insert 2 (insert 1 (insert 0 ∅))) y - Rs (insert 3 (insert 2 (insert 1 (insert 0 ∅)))) y) := by
    rw [h4]; nth_rewrite 1 [← h0]; ring
  rw [this]
  exact add_mem (add_mem (add_mem (Rs_step _ _ _) (Rs_step _ _ _)) (Rs_step _ _ _)) (Rs_step _ _ _)

def e0 : Fin 4 →₀ ℕ := fin4 1 0 2 0

def N : Ideal A where
  carrier := {f | ∀ n ≤ e0, coeff n f = 0}
  add_mem' := by
    intro a b ha hb n hn
    rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' := by intro n _; simp
  smul_mem' := by
    intro c f hf n hn
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have : v ≤ e0 := le_trans (by rw [← huv]; exact le_add_self) hn
    simp [hf v this]

lemma gq : gens 0 = monomial (fin4 1 0 0 1) 1 - monomial (fin4 0 1 1 0) 1 := by
  rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
  simp only [gens, q, M]; ring
lemma gc1 : gens 1 = monomial (fin4 0 3 0 0) 1 - monomial (fin4 2 0 1 0) 1 := by
  rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
  simp only [gens, c1, M]; ring
lemma gc2 : gens 2 = monomial (fin4 0 0 3 0) 1 - monomial (fin4 0 1 0 2) 1 := by
  rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
  simp only [gens, c2, M]; ring
lemma gc3 : gens 3 = monomial (fin4 1 0 2 0) 1 - monomial (fin4 0 2 0 1) 1 := by
  rw [monomial_one_eq_M, monomial_one_eq_M]; simp only [fin4_0, fin4_1, fin4_2, fin4_3]
  simp only [gens, c3, M]; ring

lemma memN {n m : Fin 4 →₀ ℕ} (hn : ¬ n ≤ e0) (hm : ¬ m ≤ e0) :
    ((monomial n (1:ℂ) : A) - monomial m 1) ∈ N := by
  intro y hy
  by_contra h
  rcases coeff_ne_two h with rfl | rfl
  · exact hn hy
  · exact hm hy

lemma not_le_e0 {n : Fin 4 →₀ ℕ} (t : Fin 4) (h : e0 t < n t) : ¬ n ≤ e0 := fun hle =>
  absurd (hle t) (not_le.mpr h)

lemma c3_notin_I : c3 ∉ I := by
  have hIN : I ≤ N := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · have := gq; simp only [gens] at this; rw [this]
      exact memN (not_le_e0 3 (by simp [e0])) (not_le_e0 1 (by simp [e0]))
    · have := gc1; simp only [gens] at this; rw [this]
      exact memN (not_le_e0 1 (by simp [e0])) (not_le_e0 0 (by simp [e0]))
    · have := gc2; simp only [gens] at this; rw [this]
      exact memN (not_le_e0 2 (by simp [e0])) (not_le_e0 1 (by simp [e0]))
  intro h
  have h1 := hIN h e0 le_rfl
  have h3 : c3 = monomial e0 1 - monomial (fin4 0 2 0 1) 1 := gc3
  have hne : e0 ≠ fin4 0 2 0 1 := by
    intro he; have := congrArg (fun f => f 0) he; simp [e0] at this
  rw [h3, map_sub, coeff_monomial_same, coeff_monomial, if_neg hne] at h1
  simp at h1

lemma colon_iff (r : A) : r ∈ (⊥ : Submodule A (A ⧸ I)).colon {Ideal.Quotient.mk I c3} ↔
    r * c3 ∈ I := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk I (r * c3) = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

lemma colon_eq : (⊥ : Submodule A (A ⧸ I)).colon {Ideal.Quotient.mk I c3} =
    IsLocalRing.maximalIdeal A := by
  ext r
  constructor
  · intro hr
    rw [colon_iff] at hr
    by_contra hm
    rw [IsLocalRing.notMem_maximalIdeal] at hm
    obtain ⟨u, rfl⟩ := hm
    apply c3_notin_I
    have : c3 = (↑u⁻¹ : A) * (↑u * c3) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact I.mul_mem_left _ hr
  · intro hr
    rw [mem_m] at hr
    have hs := span_X r hr
    have hle : Ideal.span (Set.range (X : Fin 4 → A)) ≤
        (⊥ : Submodule A (A ⧸ I)).colon {Ideal.Quotient.mk I c3} := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (colon_iff _).mpr (Xc3 j)
    exact hle hs

lemma assoc : IsLocalRing.maximalIdeal A ∈ associatedPrimes A (A ⧸ I) := by
  rw [AssociatedPrimes.mem_iff, IsAssociatedPrime, Submodule.isAssociatedPrime_def]
  refine ⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, Ideal.Quotient.mk I c3, ?_⟩
  rw [colon_eq, (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical]

lemma K_ne_m : K ≠ IsLocalRing.maximalIdeal A := by
  intro h
  have hX : (X 0 : A) ∈ IsLocalRing.maximalIdeal A := by rw [mem_m]; simp
  rw [← h] at hX
  have h0 : phi (X 0) = 0 := hX
  rw [phi_X] at h0
  have := congrArg (coeff (Finsupp.single 0 4)) h0
  simp [sa, X_pow_eq] at this

lemma local_cond : ∀ Q : Ideal A, Q.IsPrime → I ≤ Q → Q ≠ IsLocalRing.maximalIdeal A →
    ∀ x ∈ I.radical, ∃ s ∉ Q, s * x ∈ I := by
  intro Q hQ hIQ hQm x hx
  rw [rad_eq] at hx
  obtain ⟨i, hi, r, rfl⟩ := P_decomp (K_le_P hx)
  have : ∃ j, (X j : A) ∉ Q := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hQm
    apply le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top)
    intro y hy
    rw [mem_m] at hy
    have : Ideal.span (Set.range (X : Fin 4 → A)) ≤ Q := Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩; exact hall j)
    exact this (span_X y hy)
  obtain ⟨j, hj⟩ := this
  refine ⟨X j, hj, ?_⟩
  have : X j * (i + r * c3) = X j * i + r * (X j * c3) := by ring
  rw [this]
  exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ (Xc3 j))

lemma rank_I : I.spanFinrank ≤ 3 := by
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A)
    (s := ({q, c1, c2} : Set A)) (by simp)
  have h2 : ({q, c1, c2} : Set A).ncard ≤ 3 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have := Set.ncard_insert_le c1 ({c2} : Set A)
    rw [Set.ncard_singleton] at this
    omega
  exact h1.trans h2

end
end OMA.Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490031.main) := by
  intro h
  have := h 4 OMA.Cex.I (by rw [OMA.Cex.rad_eq]; exact OMA.Cex.K_prime)
    (by rw [OMA.Cex.rad_eq]; exact OMA.Cex.K_ne_m) OMA.Cex.local_cond OMA.Cex.assoc
  have h3 := OMA.Cex.rank_I
  omega
