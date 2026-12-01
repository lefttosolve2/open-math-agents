import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1
/-! Pencil count for @bennybuoy (#80606). The polynomial degree and four-point cap lemmas are from @Progren, Erdos101.erdos_101.R3.H2.R1.H2.R2. -/
open EuclideanGeometry MvPolynomial
open scoped Classical
namespace Pencil80606
lemma fin2_finsupp_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma totalDegree_eq_sup_fin2 (p : MvPolynomial (Fin 2) ℝ) :
    p.totalDegree = p.support.sup (fun d => d 0 + d 1) := by
  simp only [MvPolynomial.totalDegree, fin2_finsupp_sum]

lemma totalDegree_pos_of_irreducible {p : MvPolynomial (Fin 2) ℝ} (hp : Irreducible p) :
    1 ≤ p.totalDegree := by
  by_contra h
  have h0 : p.totalDegree = 0 := by omega
  have hC : p = C (coeff 0 p) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : coeff 0 p ≠ 0 := by
    intro hc
    apply hp.ne_zero
    rw [hC, hc, map_zero]
  apply hp.not_isUnit
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

lemma linear_zero_set_collinear {G : MvPolynomial (Fin 2) ℝ} (hdeg : G.totalDegree = 1) :
    Collinear ℝ {p : ℝ² | MvPolynomial.eval (fun i => p i) G = 0} := by
  let a : ℝ := G.coeff (Finsupp.single 0 1)
  let b : ℝ := G.coeff (Finsupp.single 1 1)
  let c : ℝ := G.coeff 0
  have hlin : ∀ p : ℝ², MvPolynomial.eval (fun i => p i) G = a * p 0 + b * p 1 + c := by
    intro p
    rw [MvPolynomial.eval_eq']
    have hsub : G.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
      intro d hd
      have hle_deg : d 0 + d 1 ≤ G.totalDegree := by
        rw [totalDegree_eq_sup_fin2]
        exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
      have hle : d 0 + d 1 ≤ 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · omega
    rw [Finset.sum_subset hsub (fun d _ hd => by
      have hd0 : coeff d G = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [hd0, zero_mul])]
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
    have h12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [a, b, c, Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
      Finsupp.single_eq_same, pow_one]
    have h01' : (Finsupp.single (0 : Fin 2) 1) 1 = 0 := by simp
    have h10' : (Finsupp.single (1 : Fin 2) 1) 0 = 0 := by simp
    rw [h01', h10']
    ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : G.totalDegree = 0 := by
      rw [totalDegree_eq_sup_fin2]
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro d hd
      have hle_deg : d 0 + d 1 ≤ G.totalDegree := by
        rw [totalDegree_eq_sup_fin2]
        exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
      have hle : d 0 + d 1 ≤ 1 := by omega
      have hne0 : G.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases hd0 with h0' | h0' <;> rcases hd1 with h1' | h1'
      · omega
      · exfalso; apply hne0; convert h.2; ext i; fin_cases i <;> simp [h0', h1']
      · exfalso; apply hne0; convert h.1; ext i; fin_cases i <;> simp [h0', h1']
      · omega
    omega
  by_cases hne : ({p : ℝ² | MvPolynomial.eval (fun i => p i) G = 0}).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    rw [collinear_iff_of_mem hp0]
    let v : ℝ² := WithLp.toLp 2 ![-b, a]
    refine ⟨v, fun p hp => ?_⟩
    have hp0' : a * p0 0 + b * p0 1 + c = 0 := by rwa [← hlin]
    have hp' : a * p 0 + b * p 1 + c = 0 := by rwa [← hlin]
    rcases hab with ha | hb
    · refine ⟨(p 1 - p0 1) / a, ?_⟩
      ext i; fin_cases i
      · change p 0 = (p 1 - p0 1) / a * (-b) + p0 0
        field_simp; linarith
      · change p 1 = (p 1 - p0 1) / a * a + p0 1
        field_simp; linarith
    · refine ⟨-(p 0 - p0 0) / b, ?_⟩
      ext i; fin_cases i
      · change p 0 = -(p 0 - p0 0) / b * (-b) + p0 0
        field_simp; linarith
      · change p 1 = -(p 0 - p0 0) / b * a + p0 1
        field_simp; linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact collinear_empty ℝ ℝ²

lemma linear_factor_card_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {G : MvPolynomial (Fin 2) ℝ} (hdeg : G.totalDegree = 1) :
    (V.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (V.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card := by omega
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq h5
  have hWV : (W : Set ℝ²) ⊆ (V : Set ℝ²) := by
    intro p hp
    exact (Finset.mem_filter.mp (hWsub hp)).1
  have hWcol : Collinear ℝ (W : Set ℝ²) := by
    refine (linear_zero_set_collinear hdeg).subset ?_
    intro p hp
    exact (Finset.mem_filter.mp (hWsub hp)).2
  exact hnc (W : Set ℝ²) hWV W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol
end Pencil80606

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro S hS P irr deg A hits
  let Z := S.filter (fun p => eval (fun i => p i) P = 0)
  have cap : Z.card ≤ 4 := Pencil80606.linear_factor_card_le_four hS
    (le_antisymm deg (Pencil80606.totalDegree_pos_of_irreducible irr))
  let join := fun v : ℝ² × ℝ² => line[ℝ,v.1,v.2]
  have sub : A ⊆ (Z ×ˢ S).image join := by
    intro L hL
    obtain ⟨p,hp,q,hq,_,hz,eq⟩ := hits L hL
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp,hz⟩,hq⟩,eq⟩
  calc
    A.card ≤ _ := Finset.card_le_card sub
    _ ≤ (Z ×ˢ S).card := Finset.card_image_le
    _ = Z.card * S.card := Finset.card_product ..
    _ ≤ 4 * S.card := Nat.mul_le_mul_right _ cap
