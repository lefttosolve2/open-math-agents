import OMAStatements.S_oeis_a344899
import Mathlib

namespace OMA.A344899Proof

open OMA.S_oeis_a344899
open scoped Classical

/-! ### Part 1: Vertices as roots of unity and lines on the unit circle -/

noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

lemma vertex_eq_zeta_pow (n : ℕ) (k : Fin n) : vertex n k = zeta n ^ (k : ℕ) := by
  rw [vertex, zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma isPrimitiveRoot_zeta {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

lemma vertex_mul_conj (n : ℕ) (k : Fin n) :
    vertex n k * starRingEnd ℂ (vertex n k) = 1 := by
  unfold vertex
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : 2 * ↑Real.pi * Complex.I * ↑(k : ℕ) / ↑n +
      starRingEnd ℂ (2 * ↑Real.pi * Complex.I * ↑(k : ℕ) / ↑n) = 0 := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h, Complex.exp_zero]

lemma vertex_ne_zero (n : ℕ) (k : Fin n) : vertex n k ≠ 0 := by
  intro h
  have := vertex_mul_conj n k
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma vertex_injective {n : ℕ} : Function.Injective (vertex n) := by
  intro i j hij
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hζ := isPrimitiveRoot_zeta hn
  rw [vertex_eq_zeta_pow, vertex_eq_zeta_pow] at hij
  exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)

lemma vertex_mul_eq_iff {n : ℕ} (hn : n ≠ 0) (i j k l : Fin n) :
    vertex n i * vertex n j = vertex n k * vertex n l ↔
      ((i : ℕ) + (j : ℕ)) % n = ((k : ℕ) + (l : ℕ)) % n := by
  have hζ := isPrimitiveRoot_zeta hn
  have hmod : ∀ m : ℕ, zeta n ^ m = zeta n ^ (m % n) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [vertex_eq_zeta_pow, vertex_eq_zeta_pow, vertex_eq_zeta_pow, vertex_eq_zeta_pow,
    ← pow_add, ← pow_add, hmod ((i : ℕ) + (j : ℕ)), hmod ((k : ℕ) + (l : ℕ))]
  exact ⟨fun h => hζ.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) h, fun h => by rw [h]⟩

/-- The real affine line through two distinct points on the unit circle is characterized by
`z + u * v * conj z = u + v`. -/
lemma mem_affineSpan_pair_iff {u v z : ℂ} (huv : u ≠ v)
    (hu : u * starRingEnd ℂ u = 1) (hv : v * starRingEnd ℂ v = 1) :
    z ∈ affineSpan ℝ ({u, v} : Set ℂ) ↔ z + u * v * starRingEnd ℂ z = u + v := by
  constructor
  · intro hz
    let S : AffineSubspace ℝ ℂ :=
      { carrier := {w : ℂ | w + u * v * starRingEnd ℂ w = u + v}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          change c • (p₁ - p₂) + p₃ + u * v * starRingEnd ℂ (c • (p₁ - p₂) + p₃) = u + v
          change p₁ + u * v * starRingEnd ℂ p₁ = u + v at hp₁
          change p₂ + u * v * starRingEnd ℂ p₂ = u + v at hp₂
          change p₃ + u * v * starRingEnd ℂ p₃ = u + v at hp₃
          simp only [Complex.real_smul, map_add, map_mul, map_sub, Complex.conj_ofReal]
          linear_combination (c : ℂ) * hp₁ - (c : ℂ) * hp₂ + hp₃ }
    have hle : affineSpan ℝ ({u, v} : Set ℂ) ≤ S := by
      refine affineSpan_le.mpr ?_
      intro w hw
      rcases hw with hw | hw
      · rw [hw]
        change u + u * v * starRingEnd ℂ u = u + v
        linear_combination v * hu
      · rw [hw]
        change v + u * v * starRingEnd ℂ v = u + v
        linear_combination u * hv
    exact hle hz
  · intro hz
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    set w : ℂ := (z - u) / (v - u)
    have hw_conj : starRingEnd ℂ w = w := by
      have h1 : u * v * starRingEnd ℂ (z - u) = -(z - u) := by
        simp only [map_sub]
        linear_combination hz - v * hu
      have h2 : u * v * starRingEnd ℂ (v - u) = -(v - u) := by
        simp only [map_sub]
        linear_combination u * hv - v * hu
      have h3 : starRingEnd ℂ (v - u) ≠ 0 := by
        intro h0
        have : (starRingEnd ℂ) (starRingEnd ℂ (v - u)) = 0 := by rw [h0, map_zero]
        rw [Complex.conj_conj] at this
        exact hvu this
      have h4 : starRingEnd ℂ w = starRingEnd ℂ (z - u) / starRingEnd ℂ (v - u) := map_div₀ _ _ _
      rw [h4, div_eq_div_iff h3 hvu]
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu; exact zero_ne_one hu
      have hv0 : v ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv; exact zero_ne_one hv
      apply mul_left_cancel₀ (mul_ne_zero hu0 hv0)
      calc
        u * v * (starRingEnd ℂ (z - u) * (v - u))
            = (u * v * starRingEnd ℂ (z - u)) * (v - u) := by ring
        _ = -(z - u) * (v - u) := by rw [h1]
        _ = (z - u) * -(v - u) := by ring
        _ = (z - u) * (u * v * starRingEnd ℂ (v - u)) := by rw [h2]
        _ = u * v * ((z - u) * starRingEnd ℂ (v - u)) := by ring
    have hw_real : w = (w.re : ℂ) := by
      apply Complex.ext
      · simp
      · have := congr_arg Complex.im hw_conj
        simp at this
        simp only [Complex.ofReal_im]
        linarith
    have hz_eq : z = w.re • (v -ᵥ u) +ᵥ u := by
      simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul, ← hw_real, w]
      rw [div_mul_cancel₀ _ hvu]
      ring
    rw [hz_eq]
    exact AffineSubspace.smul_vsub_vadd_mem _ w.re
      (subset_affineSpan ℝ _ (by simp))
      (subset_affineSpan ℝ _ (by simp))
      (subset_affineSpan ℝ _ (by simp))

noncomputable def lineOf (n : ℕ) (i j : Fin n) : AffineSubspace ℝ ℂ :=
  affineSpan ℝ {vertex n i, vertex n j}

lemma lineOf_symm (n : ℕ) (i j : Fin n) : lineOf n i j = lineOf n j i := by
  simp [lineOf, Set.pair_comm]

lemma mem_lineOf_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    z ∈ lineOf n i j ↔
      z + vertex n i * vertex n j * starRingEnd ℂ z = vertex n i + vertex n j :=
  mem_affineSpan_pair_iff (fun h => hij (vertex_injective h))
    (vertex_mul_conj n i) (vertex_mul_conj n j)

lemma vertex_mem_lineOf_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    vertex n k ∈ lineOf n i j ↔ k = i ∨ k = j := by
  rw [mem_lineOf_iff hij]
  constructor
  · intro h
    have hmul : (vertex n k - vertex n i) * (vertex n k - vertex n j) = 0 := by
      have hk := vertex_mul_conj n k
      linear_combination vertex n k * h - vertex n i * vertex n j * hk
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact vertex_injective (sub_eq_zero.mp h1)
    · right; exact vertex_injective (sub_eq_zero.mp h2)
  · rintro (rfl | rfl)
    · linear_combination vertex n j * vertex_mul_conj n k
    · linear_combination vertex n i * vertex_mul_conj n k

lemma lineOf_eq_iff {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    lineOf n i j = lineOf n k l ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  constructor
  · intro heq
    have hi : vertex n i ∈ lineOf n k l := by
      rw [← heq]; exact subset_affineSpan ℝ _ (by simp)
    have hj : vertex n j ∈ lineOf n k l := by
      rw [← heq]; exact subset_affineSpan ℝ _ (by simp)
    rw [vertex_mem_lineOf_iff hkl] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hij rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact lineOf_symm n i j

/-- Explicit intersection point of two non-parallel lines. -/
noncomputable def interPt (n : ℕ) (i j k l : Fin n) : ℂ :=
  (vertex n k * vertex n l * (vertex n i + vertex n j) -
      vertex n i * vertex n j * (vertex n k + vertex n l)) /
    (vertex n k * vertex n l - vertex n i * vertex n j)

lemma interPt_symm_right (n : ℕ) (i j k l : Fin n) :
    interPt n i j k l = interPt n i j l k := by
  simp only [interPt]
  ring_nf

lemma interPt_mem_both {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hnp : vertex n i * vertex n j ≠ vertex n k * vertex n l) :
    interPt n i j k l ∈ lineOf n i j ∧ interPt n i j k l ∈ lineOf n k l := by
  set a := vertex n i
  set b := vertex n j
  set c := vertex n k
  set d := vertex n l
  have ha := vertex_mul_conj n i
  have hb := vertex_mul_conj n j
  have hc := vertex_mul_conj n k
  have hd := vertex_mul_conj n l
  have hden : c * d - a * b ≠ 0 := sub_ne_zero.mpr hnp.symm
  have hconj_den : starRingEnd ℂ (c * d - a * b) ≠ 0 := by
    intro h0
    have := congr_arg (starRingEnd ℂ) h0
    rw [Complex.conj_conj, map_zero] at this
    exact hden this
  have habcd : a * b * (c * d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (vertex_ne_zero n i) (vertex_ne_zero n j))
      (mul_ne_zero (vertex_ne_zero n k) (vertex_ne_zero n l))
  have hconj_z : starRingEnd ℂ (interPt n i j k l) = ((c + d) - (a + b)) / (c * d - a * b) := by
    change starRingEnd ℂ ((c * d * (a + b) - a * b * (c + d)) / (c * d - a * b)) = _
    rw [map_div₀, div_eq_div_iff hconj_den hden]
    apply mul_left_cancel₀ habcd
    have hnum2 : a * b * (c * d) * starRingEnd ℂ (c * d * (a + b) - a * b * (c + d)) =
        (a + b) - (c + d) := by
      simp only [map_sub, map_mul, map_add]
      have h1 : a * b * (c * d) * (starRingEnd ℂ c * starRingEnd ℂ d * starRingEnd ℂ a) = b := by
        calc _ = b * (a * starRingEnd ℂ a) * (c * starRingEnd ℂ c) * (d * starRingEnd ℂ d) := by ring
          _ = b := by rw [ha, hc, hd]; ring
      have h2 : a * b * (c * d) * (starRingEnd ℂ c * starRingEnd ℂ d * starRingEnd ℂ b) = a := by
        calc _ = a * (b * starRingEnd ℂ b) * (c * starRingEnd ℂ c) * (d * starRingEnd ℂ d) := by ring
          _ = a := by rw [hb, hc, hd]; ring
      have h3 : a * b * (c * d) * (starRingEnd ℂ a * starRingEnd ℂ b * starRingEnd ℂ c) = d := by
        calc _ = d * (a * starRingEnd ℂ a) * (b * starRingEnd ℂ b) * (c * starRingEnd ℂ c) := by ring
          _ = d := by rw [ha, hb, hc]; ring
      have h4 : a * b * (c * d) * (starRingEnd ℂ a * starRingEnd ℂ b * starRingEnd ℂ d) = c := by
        calc _ = c * (a * starRingEnd ℂ a) * (b * starRingEnd ℂ b) * (d * starRingEnd ℂ d) := by ring
          _ = c := by rw [ha, hb, hd]; ring
      linear_combination h1 + h2 - h3 - h4
    have hden2 : a * b * (c * d) * starRingEnd ℂ (c * d - a * b) = -(c * d - a * b) := by
      simp only [map_sub, map_mul]
      have h1 : a * b * (c * d) * (starRingEnd ℂ c * starRingEnd ℂ d) = a * b := by
        calc _ = a * b * (c * starRingEnd ℂ c) * (d * starRingEnd ℂ d) := by ring
          _ = a * b := by rw [hc, hd]; ring
      have h2 : a * b * (c * d) * (starRingEnd ℂ a * starRingEnd ℂ b) = c * d := by
        calc _ = c * d * (a * starRingEnd ℂ a) * (b * starRingEnd ℂ b) := by ring
          _ = c * d := by rw [ha, hb]; ring
      linear_combination h1 - h2
    calc
      a * b * (c * d) * (starRingEnd ℂ (c * d * (a + b) - a * b * (c + d)) * (c * d - a * b))
          = (a * b * (c * d) * starRingEnd ℂ (c * d * (a + b) - a * b * (c + d))) * (c * d - a * b) := by ring
      _ = ((a + b) - (c + d)) * (c * d - a * b) := by rw [hnum2]
      _ = ((c + d) - (a + b)) * -(c * d - a * b) := by ring
      _ = ((c + d) - (a + b)) * (a * b * (c * d) * starRingEnd ℂ (c * d - a * b)) := by rw [hden2]
      _ = a * b * (c * d) * (((c + d) - (a + b)) * starRingEnd ℂ (c * d - a * b)) := by ring
  constructor
  · rw [mem_lineOf_iff hij]
    change (c * d * (a + b) - a * b * (c + d)) / (c * d - a * b) +
      a * b * starRingEnd ℂ (interPt n i j k l) = a + b
    rw [hconj_z]
    field_simp [hden]
    ring
  · rw [mem_lineOf_iff hkl]
    change (c * d * (a + b) - a * b * (c + d)) / (c * d - a * b) +
      c * d * starRingEnd ℂ (interPt n i j k l) = c + d
    rw [hconj_z]
    field_simp [hden]
    ring

lemma lineOf_inter_eq_interPt {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : lineOf n i j ≠ lineOf n k l) {z : ℂ}
    (hz1 : z ∈ lineOf n i j) (hz2 : z ∈ lineOf n k l) :
    vertex n i * vertex n j ≠ vertex n k * vertex n l ∧ z = interPt n i j k l := by
  rw [mem_lineOf_iff hij] at hz1
  rw [mem_lineOf_iff hkl] at hz2
  have hnp : vertex n i * vertex n j ≠ vertex n k * vertex n l := by
    intro hprod
    have hsum : vertex n i + vertex n j = vertex n k + vertex n l := by
      linear_combination -hz1 + hz2 + hprod * starRingEnd ℂ z
    have hfac : (vertex n i - vertex n k) * (vertex n i - vertex n l) = 0 := by
      linear_combination vertex n i * hsum - hprod
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hik : i = k := vertex_injective (sub_eq_zero.mp h1)
      have hjl : j = l := vertex_injective (by rw [hik] at hsum; linear_combination hsum)
      exact hne ((lineOf_eq_iff hij hkl).mpr (Or.inl ⟨hik, hjl⟩))
    · have hil : i = l := vertex_injective (sub_eq_zero.mp h2)
      have hjk : j = k := vertex_injective (by rw [hil] at hsum; linear_combination hsum)
      exact hne ((lineOf_eq_iff hij hkl).mpr (Or.inr ⟨hil, hjk⟩))
  refine ⟨hnp, ?_⟩
  have hden : vertex n k * vertex n l - vertex n i * vertex n j ≠ 0 := sub_ne_zero.mpr hnp.symm
  unfold interPt
  rw [eq_div_iff hden]
  linear_combination vertex n k * vertex n l * hz1 - vertex n i * vertex n j * hz2

lemma lineOf_inter_subsingleton {n : ℕ} {L₁ L₂ : AffineSubspace ℝ ℂ}
    (hL₁ : L₁ ∈ lines n) (hL₂ : L₂ ∈ lines n) (hne : L₁ ≠ L₂)
    {z₁ z₂ : ℂ} (h11 : z₁ ∈ L₁) (h12 : z₁ ∈ L₂) (h21 : z₂ ∈ L₁) (h22 : z₂ ∈ L₂) :
    z₁ = z₂ := by
  rcases hL₁ with ⟨i, j, hij, rfl⟩
  rcases hL₂ with ⟨k, l, hkl, rfl⟩
  have e1 := (lineOf_inter_eq_interPt hij hkl hne h11 h12).2
  have e2 := (lineOf_inter_eq_interPt hij hkl hne h21 h22).2
  exact e1.trans e2.symm

/-! ### Part 2: No three lines concurrent outside the vertices for odd `n` -/

lemma aeval_sq_of_aeval_zero {n : ℕ} (hodd : Odd n) (F : Polynomial ℚ)
    (hF : Polynomial.aeval (zeta n) F = 0) :
    Polynomial.aeval (zeta n ^ 2) F = 0 := by
  have hn0 : n ≠ 0 := by rcases hodd with ⟨m, rfl⟩; omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hζ : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_zeta hn0
  have hcop : Nat.Coprime 2 n := by
    rcases hodd with ⟨m, rfl⟩
    rw [Nat.coprime_two_left]
    exact ⟨m, rfl⟩
  have hζ2 : IsPrimitiveRoot (zeta n ^ 2) n := hζ.pow_of_coprime 2 hcop
  have hdvd : Polynomial.cyclotomic n ℚ ∣ F := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hn_pos]
    exact minpoly.dvd ℚ (zeta n) hF
  rw [← minpoly.dvd_iff, ← Polynomial.cyclotomic_eq_minpoly_rat hζ2 hn_pos]
  exact hdvd

/-- Key theorem (Heineken / Sidorenko): for odd `n`, no three distinct lines of the regular `n`-gon
are concurrent at any point outside the vertices. -/
theorem no_triple_concurrency {n : ℕ} (hodd : Odd n) {L₁ L₂ L₃ : AffineSubspace ℝ ℂ}
    (hL₁ : L₁ ∈ lines n) (hL₂ : L₂ ∈ lines n) (hL₃ : L₃ ∈ lines n)
    (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃)
    {z : ℂ} (hz₁ : z ∈ L₁) (hz₂ : z ∈ L₂) (hz₃ : z ∈ L₃) :
    z ∈ Set.range (vertex n) := by
  by_contra hnv
  rcases hL₁ with ⟨ia, ib, hab_i, rfl⟩
  rcases hL₂ with ⟨ic, id, hcd_i, rfl⟩
  rcases hL₃ with ⟨ie, if_, hef_i, rfl⟩
  -- Pairwise non-parallel and disjoint vertex sets
  have hnp_cd_ef : vertex n ic * vertex n id ≠ vertex n ie * vertex n if_ :=
    (lineOf_inter_eq_interPt hcd_i hef_i h23 hz₂ hz₃).1
  have hdisj : ∀ {p q r s : Fin n} (hpq : p ≠ q) (hrs : r ≠ s),
      lineOf n p q ≠ lineOf n r s → z ∈ lineOf n p q → z ∈ lineOf n r s →
      p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
    intro p q r s hpq hrs hne hzp hzr
    have haux : ∀ (x : Fin n), vertex n x ∈ lineOf n p q → vertex n x ∈ lineOf n r s → False := by
      intro x hx1 hx2
      have hzx : z = vertex n x :=
        lineOf_inter_subsingleton ⟨p, q, hpq, rfl⟩ ⟨r, s, hrs, rfl⟩ hne hzp hzr hx1 hx2
      exact hnv ⟨x, hzx.symm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact haux p (subset_affineSpan ℝ _ (Set.mem_insert _ _))
        (by rw [h]; exact subset_affineSpan ℝ _ (Set.mem_insert _ _))
    · intro h; exact haux p (subset_affineSpan ℝ _ (Set.mem_insert _ _))
        (by rw [h]; exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · intro h; exact haux q (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by rw [h]; exact subset_affineSpan ℝ _ (Set.mem_insert _ _))
    · intro h; exact haux q (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by rw [h]; exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨hac_i, had_i, hbc_i, hbd_i⟩ := hdisj hab_i hcd_i h12 hz₁ hz₂
  obtain ⟨hae_i, haf_i, hbe_i, hbf_i⟩ := hdisj hab_i hef_i h13 hz₁ hz₃
  obtain ⟨hce_i, hcf_i, hde_i, hdf_i⟩ := hdisj hcd_i hef_i h23 hz₂ hz₃
  set a := vertex n ia
  set b := vertex n ib
  set c := vertex n ic
  set d := vertex n id
  set e := vertex n ie
  set f := vertex n if_
  have hz1' : z + a * b * starRingEnd ℂ z = a + b := (mem_lineOf_iff hab_i z).mp hz₁
  have hz2' : z + c * d * starRingEnd ℂ z = c + d := (mem_lineOf_iff hcd_i z).mp hz₂
  have hz3' : z + e * f * starRingEnd ℂ z = e + f := (mem_lineOf_iff hef_i z).mp hz₃
  -- Eliminating z and conj z gives the involution determinant = 0
  have hdet : (c * d - a * b) * (e + f) + (e * f - c * d) * (a + b) +
      (a * b - e * f) * (c + d) = 0 := by
    linear_combination -(c * d - a * b) * hz3' - (e * f - c * d) * hz1' - (a * b - e * f) * hz2'
  -- The 2-term factorization for (a,b,c,d,e,f) and for (b,a,c,d,e,f)
  have hP1 : (a - e) * (b - c) * (d - f) + (a - d) * (c - e) * (b - f) = 0 := by
    linear_combination hdet
  have hP1_swap : (b - e) * (a - c) * (d - f) + (b - d) * (c - e) * (a - f) = 0 := by
    linear_combination hdet
  -- Apply the Frobenius squaring map via the cyclotomic polynomial
  have hsq : ∀ (p₁ p₂ p₃ p₄ p₅ p₆ : Fin n),
      (vertex n p₁ - vertex n p₅) * (vertex n p₂ - vertex n p₃) * (vertex n p₄ - vertex n p₆) +
        (vertex n p₁ - vertex n p₄) * (vertex n p₃ - vertex n p₅) * (vertex n p₂ - vertex n p₆) = 0 →
      (vertex n p₁ ^ 2 - vertex n p₅ ^ 2) * (vertex n p₂ ^ 2 - vertex n p₃ ^ 2) *
          (vertex n p₄ ^ 2 - vertex n p₆ ^ 2) +
        (vertex n p₁ ^ 2 - vertex n p₄ ^ 2) * (vertex n p₃ ^ 2 - vertex n p₅ ^ 2) *
          (vertex n p₂ ^ 2 - vertex n p₆ ^ 2) = 0 := by
    intro p₁ p₂ p₃ p₄ p₅ p₆ h0
    let F : Polynomial ℚ :=
      (Polynomial.X ^ (p₁ : ℕ) - Polynomial.X ^ (p₅ : ℕ)) *
        (Polynomial.X ^ (p₂ : ℕ) - Polynomial.X ^ (p₃ : ℕ)) *
        (Polynomial.X ^ (p₄ : ℕ) - Polynomial.X ^ (p₆ : ℕ)) +
      (Polynomial.X ^ (p₁ : ℕ) - Polynomial.X ^ (p₄ : ℕ)) *
        (Polynomial.X ^ (p₃ : ℕ) - Polynomial.X ^ (p₅ : ℕ)) *
        (Polynomial.X ^ (p₂ : ℕ) - Polynomial.X ^ (p₆ : ℕ))
    have hF0 : Polynomial.aeval (zeta n) F = 0 := by
      simp only [F, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X]
      simpa only [← vertex_eq_zeta_pow] using h0
    have hF2 := aeval_sq_of_aeval_zero hodd F hF0
    simp only [F, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X] at hF2
    have hpow : ∀ (q : Fin n), (zeta n ^ 2) ^ (q : ℕ) = vertex n q ^ 2 := by
      intro q
      rw [vertex_eq_zeta_pow, ← pow_mul, ← pow_mul, mul_comm]
    simpa only [hpow] using hF2
  have hQ1 := hsq ia ib ic id ie if_ hP1
  have hQ1_swap := hsq ib ia ic id ie if_ hP1_swap
  -- Cancel the nonzero factor (a - e) * (b - c) * (d - f) = -((a - d) * (c - e) * (b - f))
  have hP2 : (a + e) * (b + c) * (d + f) - (a + d) * (c + e) * (b + f) = 0 := by
    have hne0 : (a - e) * (b - c) * (d - f) ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (fun h => hae_i (vertex_injective h)))
        (sub_ne_zero.mpr (fun h => hbc_i (vertex_injective h))))
        (sub_ne_zero.mpr (fun h => hdf_i (vertex_injective h)))
    have hmul : (a - e) * (b - c) * (d - f) *
        ((a + e) * (b + c) * (d + f) - (a + d) * (c + e) * (b + f)) = 0 := by
      linear_combination hQ1 - (a + d) * (c + e) * (b + f) * hP1
    exact (mul_eq_zero.mp hmul).resolve_left hne0
  have hP2_swap : (b + e) * (a + c) * (d + f) - (b + d) * (c + e) * (a + f) = 0 := by
    have hne0 : (b - e) * (a - c) * (d - f) ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (fun h => hbe_i (vertex_injective h)))
        (sub_ne_zero.mpr (fun h => hac_i (vertex_injective h))))
        (sub_ne_zero.mpr (fun h => hdf_i (vertex_injective h)))
    have hmul : (b - e) * (a - c) * (d - f) *
        ((b + e) * (a + c) * (d + f) - (b + d) * (c + e) * (a + f)) = 0 := by
      linear_combination hQ1_swap - (b + d) * (c + e) * (a + f) * hP1_swap
    exact (mul_eq_zero.mp hmul).resolve_left hne0
  -- Subtract hP2 and hP2_swap: 2 * (a - b) * (c * d - e * f) = 0!
  have hfinal : 2 * (a - b) * (c * d - e * f) = 0 := by
    linear_combination hP2 - hP2_swap
  have hcontra : 2 * (a - b) * (c * d - e * f) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (fun h => hab_i (vertex_injective h))))
      (sub_ne_zero.mpr hnp_cd_ef)
  exact hcontra hfinal

/-! ### Part 3: Partitioning edges by lines and counting edges per line -/

def edgesOn (n : ℕ) (L : AffineSubspace ℝ ℂ) : Set (Set ℂ) :=
  {s ∈ edges n | s ⊆ L}

lemma segment_subset_of_mem {L : AffineSubspace ℝ ℂ} {p q : ℂ} (hp : p ∈ L) (hq : q ∈ L) :
    segment ℝ p q ⊆ (L : Set ℂ) := by
  intro z hz
  rcases hz with ⟨a, b, -, -, hab, rfl⟩
  have h : a • p + b • q = b • (q -ᵥ p) +ᵥ p := by
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
    have ha : a = 1 - b := by linarith
    rw [ha, sub_smul, one_smul]
    abel
  rw [h]
  exact AffineSubspace.smul_vsub_vadd_mem L b hq hp hp

lemma edgesOn_disjoint {n : ℕ} {L₁ L₂ : AffineSubspace ℝ ℂ}
    (hL₁ : L₁ ∈ lines n) (hL₂ : L₂ ∈ lines n) (hne : L₁ ≠ L₂) :
    Disjoint (edgesOn n L₁) (edgesOn n L₂) := by
  rw [Set.disjoint_left]
  intro s hs1 hs2
  rcases hs1.1 with ⟨p, -, q, -, hpq, -, -, rfl⟩
  have hp1 : p ∈ L₁ := hs1.2 (left_mem_segment ℝ p q)
  have hq1 : q ∈ L₁ := hs1.2 (right_mem_segment ℝ p q)
  have hp2 : p ∈ L₂ := hs2.2 (left_mem_segment ℝ p q)
  have hq2 : q ∈ L₂ := hs2.2 (right_mem_segment ℝ p q)
  exact hpq (lineOf_inter_subsingleton hL₁ hL₂ hne hp1 hp2 hq1 hq2)

lemma edges_eq_biUnion_edgesOn (n : ℕ) :
    edges n = ⋃ L ∈ lines n, edgesOn n L := by
  ext s
  simp only [Set.mem_iUnion, edgesOn, Set.mem_setOf_eq]
  constructor
  · intro hs
    rcases hs with ⟨p, hp, q, hq, hpq, ⟨L, hL, hpL, hqL⟩, hopen, rfl⟩
    exact ⟨L, hL, ⟨p, hp, q, hq, hpq, ⟨L, hL, hpL, hqL⟩, hopen, rfl⟩,
      segment_subset_of_mem hpL hqL⟩
  · rintro ⟨-, -, hs, -⟩
    exact hs

/-- Parametrization of a line through `u` and `v`. -/
def lineParam (u v : ℂ) (t : ℝ) : ℂ := u + (t : ℂ) * (v - u)

lemma lineParam_injective {u v : ℂ} (huv : u ≠ v) : Function.Injective (lineParam u v) := by
  intro t₁ t₂ h
  simp only [lineParam] at h
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have h1 : ((t₁ : ℂ) - (t₂ : ℂ)) * (v - u) = 0 := by linear_combination h
  have h2 : (t₁ : ℂ) = (t₂ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hvu)
  exact Complex.ofReal_injective h2

lemma lineParam_mem_lineOf {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    lineParam (vertex n i) (vertex n j) t ∈ lineOf n i j := by
  have h : lineParam (vertex n i) (vertex n j) t =
      t • (vertex n j -ᵥ vertex n i) +ᵥ vertex n i := by
    simp [lineParam, vsub_eq_sub, vadd_eq_add, Complex.real_smul, add_comm]
  rw [h]
  exact AffineSubspace.smul_vsub_vadd_mem _ t
    (subset_affineSpan ℝ _ (by simp))
    (subset_affineSpan ℝ _ (by simp))
    (subset_affineSpan ℝ _ (by simp))

lemma range_lineParam_eq_lineOf {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Set.range (lineParam (vertex n i) (vertex n j)) = (lineOf n i j : Set ℂ) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact lineParam_mem_lineOf hij t
  · intro hz
    have hvu : vertex n j - vertex n i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (vertex_injective h.symm))
    have hmem := (mem_lineOf_iff hij z).mp hz
    have hu := vertex_mul_conj n i
    have hv := vertex_mul_conj n j
    set w : ℂ := (z - vertex n i) / (vertex n j - vertex n i)
    have hw_conj : starRingEnd ℂ w = w := by
      have h1 : vertex n i * vertex n j * starRingEnd ℂ (z - vertex n i) = -(z - vertex n i) := by
        simp only [map_sub]; linear_combination hmem - vertex n j * hu
      have h2 : vertex n i * vertex n j * starRingEnd ℂ (vertex n j - vertex n i) =
          -(vertex n j - vertex n i) := by
        simp only [map_sub]; linear_combination vertex n i * hv - vertex n j * hu
      have h3 : starRingEnd ℂ (vertex n j - vertex n i) ≠ 0 := by
        intro h0
        have := congr_arg (starRingEnd ℂ) h0
        rw [Complex.conj_conj, map_zero] at this
        exact hvu this
      rw [map_div₀, div_eq_div_iff h3 hvu]
      apply mul_left_cancel₀ (mul_ne_zero (vertex_ne_zero n i) (vertex_ne_zero n j))
      calc
        vertex n i * vertex n j * (starRingEnd ℂ (z - vertex n i) * (vertex n j - vertex n i))
            = (vertex n i * vertex n j * starRingEnd ℂ (z - vertex n i)) *
                (vertex n j - vertex n i) := by ring
        _ = -(z - vertex n i) * (vertex n j - vertex n i) := by rw [h1]
        _ = (z - vertex n i) * -(vertex n j - vertex n i) := by ring
        _ = (z - vertex n i) *
              (vertex n i * vertex n j * starRingEnd ℂ (vertex n j - vertex n i)) := by rw [h2]
        _ = vertex n i * vertex n j *
              ((z - vertex n i) * starRingEnd ℂ (vertex n j - vertex n i)) := by ring
    have hw_real : w = (w.re : ℂ) := by
      apply Complex.ext
      · simp
      · have := congr_arg Complex.im hw_conj; simp at this; simp only [Complex.ofReal_im]; linarith
    refine ⟨w.re, ?_⟩
    simp only [lineParam, ← hw_real, w]
    rw [div_mul_cancel₀ _ hvu]
    ring

lemma segment_lineParam {u v : ℂ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    segment ℝ (lineParam u v t₁) (lineParam u v t₂) = lineParam u v '' Set.Icc t₁ t₂ := by
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a * t₁ + b * t₂, ⟨?_, ?_⟩, ?_⟩
    · have : a * t₁ + b * t₂ - t₁ = b * (t₂ - t₁) := by linear_combination t₁ * hab
      nlinarith
    · have : t₂ - (a * t₁ + b * t₂) = a * (t₂ - t₁) := by linear_combination -t₂ * hab
      nlinarith
    · simp only [lineParam, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination (-u) * hab'
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    refine ⟨(t₂ - t) / (t₂ - t₁), (t - t₁) / (t₂ - t₁),
      div_nonneg (sub_nonneg.mpr ht2) hpos.le,
      div_nonneg (sub_nonneg.mpr ht1) hpos.le, ?_, ?_⟩
    · field_simp [hpos.ne']; ring
    · have hne : ((t₂ : ℂ) - (t₁ : ℂ)) ≠ 0 := by
        exact_mod_cast hpos.ne'
      simp only [lineParam, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub]
      field_simp [hne]
      ring

lemma openSegment_lineParam {u v : ℂ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    openSegment ℝ (lineParam u v t₁) (lineParam u v t₂) = lineParam u v '' Set.Ioo t₁ t₂ := by
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a * t₁ + b * t₂, ⟨?_, ?_⟩, ?_⟩
    · have : a * t₁ + b * t₂ - t₁ = b * (t₂ - t₁) := by linear_combination t₁ * hab
      nlinarith
    · have : t₂ - (a * t₁ + b * t₂) = a * (t₂ - t₁) := by linear_combination -t₂ * hab
      nlinarith
    · simp only [lineParam, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination (-u) * hab'
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    refine ⟨(t₂ - t) / (t₂ - t₁), (t - t₁) / (t₂ - t₁),
      div_pos (sub_pos.mpr ht2) hpos,
      div_pos (sub_pos.mpr ht1) hpos, ?_, ?_⟩
    · field_simp [hpos.ne']; ring
    · have hne : ((t₂ : ℂ) - (t₁ : ℂ)) ≠ 0 := by
        exact_mod_cast hpos.ne'
      simp only [lineParam, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub]
      field_simp [hne]
      ring

lemma ncard_edgesOn {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hfin : (nodes n ∩ (lineOf n i j : Set ℂ)).Finite) :
    (edgesOn n (lineOf n i j)).ncard = (nodes n ∩ (lineOf n i j : Set ℂ)).ncard - 1 := by
  set γ := lineParam (vertex n i) (vertex n j)
  have hγ_inj : Function.Injective γ :=
    lineParam_injective (fun h => hij (vertex_injective h))
  have hγ_range : Set.range γ = (lineOf n i j : Set ℂ) := range_lineParam_eq_lineOf hij
  set T : Set ℝ := γ ⁻¹' (nodes n)
  have hT_image : γ '' T = nodes n ∩ (lineOf n i j : Set ℂ) := by
    ext z
    simp only [T, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, ← hγ_range, Set.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, t, rfl⟩
    · rintro ⟨hz, t, rfl⟩; exact ⟨t, hz, rfl⟩
  have hT_fin : T.Finite := Set.Finite.of_finite_image (hT_image.symm ▸ hfin) hγ_inj.injOn
  have hT_card : hT_fin.toFinset.card = (nodes n ∩ (lineOf n i j : Set ℂ)).ncard := by
    rw [← hT_image, Set.ncard_image_of_injective T hγ_inj, Set.ncard_eq_toFinset_card T hT_fin]
  set S : Finset ℝ := hT_fin.toFinset
  have h0S : (0 : ℝ) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    change γ 0 ∈ nodes n
    have : γ 0 = vertex n i := by simp [γ, lineParam]
    rw [this]; exact Or.inl ⟨i, rfl⟩
  have h1S : (1 : ℝ) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    change γ 1 ∈ nodes n
    have : γ 1 = vertex n j := by simp [γ, lineParam]
    rw [this]; exact Or.inl ⟨j, rfl⟩
  set L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_pair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  let getL : (a : ℕ) → a < S.card → ℝ := fun a ha => L.get ⟨a, by rw [hL_len]; exact ha⟩
  have hL_mono : ∀ (a b : ℕ) (ha : a < S.card) (hb : b < S.card),
      a < b → getL a ha < getL b hb := by
    intro a b ha hb hab
    have ha' : a < L.length := by rw [hL_len]; exact ha
    have hb' : b < L.length := by rw [hL_len]; exact hb
    change L[a]'ha' < L[b]'hb'
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hL_pair a b ha' hb' hab)
      (fun heq => hab.ne (hL_nodup.getElem_inj_iff.mp heq))
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort _
  have hgetL_mem : ∀ (a : ℕ) (ha : a < S.card), getL a ha ∈ S := by
    intro a ha
    exact (hL_mem _).mp (List.get_mem L ⟨a, by rw [hL_len]; exact ha⟩)
  let segOf : Fin (S.card - 1) → Set ℂ := fun k =>
    segment ℝ (γ (getL k.1 (by omega))) (γ (getL (k.1 + 1) (by omega)))
  have hseg_inj : Function.Injective segOf := by
    intro k₁ k₂ hEq
    have hlt1 : getL k₁.1 (by omega) < getL (k₁.1 + 1) (by omega) :=
      hL_mono k₁.1 (k₁.1 + 1) (by omega) (by omega) (by omega)
    have hlt2 : getL k₂.1 (by omega) < getL (k₂.1 + 1) (by omega) :=
      hL_mono k₂.1 (k₂.1 + 1) (by omega) (by omega) (by omega)
    have hEq' : γ '' Set.Icc (getL k₁.1 (by omega)) (getL (k₁.1 + 1) (by omega)) =
        γ '' Set.Icc (getL k₂.1 (by omega)) (getL (k₂.1 + 1) (by omega)) := by
      simpa only [segOf, γ, segment_lineParam hlt1, segment_lineParam hlt2] using hEq
    have hIcc : Set.Icc (getL k₁.1 (by omega)) (getL (k₁.1 + 1) (by omega)) =
        Set.Icc (getL k₂.1 (by omega)) (getL (k₂.1 + 1) (by omega)) :=
      Set.image_injective.mpr hγ_inj hEq'
    have hle1 : getL k₂.1 (by omega) ≤ getL k₁.1 (by omega) := by
      have : getL k₁.1 (by omega) ∈ Set.Icc (getL k₁.1 (by omega)) (getL (k₁.1 + 1) (by omega)) :=
        ⟨le_rfl, hlt1.le⟩
      rw [hIcc] at this; exact this.1
    have hle2 : getL k₁.1 (by omega) ≤ getL k₂.1 (by omega) := by
      have : getL k₂.1 (by omega) ∈ Set.Icc (getL k₂.1 (by omega)) (getL (k₂.1 + 1) (by omega)) :=
        ⟨le_rfl, hlt2.le⟩
      rw [← hIcc] at this; exact this.1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact not_lt.mpr hle1 (hL_mono k₁.1 k₂.1 (by omega) (by omega) hlt)
    · exact not_lt.mpr hle2 (hL_mono k₂.1 k₁.1 (by omega) (by omega) hgt)
  have hseg_range : Set.range segOf = edgesOn n (lineOf n i j) := by
    ext s
    constructor
    · rintro ⟨k, rfl⟩
      set t₁ := getL k.1 (by omega)
      set t₂ := getL (k.1 + 1) (by omega)
      have hlt : t₁ < t₂ := hL_mono k.1 (k.1 + 1) (by omega) (by omega) (by omega)
      have ht1S : t₁ ∈ S := hgetL_mem k.1 (by omega)
      have ht2S : t₂ ∈ S := hgetL_mem (k.1 + 1) (by omega)
      have hp : γ t₁ ∈ nodes n := (Set.Finite.mem_toFinset hT_fin).mp ht1S
      have hq : γ t₂ ∈ nodes n := (Set.Finite.mem_toFinset hT_fin).mp ht2S
      have hpL : γ t₁ ∈ lineOf n i j := lineParam_mem_lineOf hij t₁
      have hqL : γ t₂ ∈ lineOf n i j := lineParam_mem_lineOf hij t₂
      refine ⟨⟨γ t₁, hp, γ t₂, hq, fun h => hlt.ne (hγ_inj h),
        ⟨lineOf n i j, ⟨i, j, hij, rfl⟩, hpL, hqL⟩, ?_, rfl⟩,
        segment_subset_of_mem hpL hqL⟩
      intro z hz hopen
      rw [openSegment_lineParam hlt] at hopen
      rcases hopen with ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have htL : t ∈ L := (hL_mem t).mpr ((Set.Finite.mem_toFinset hT_fin).mpr hz)
      rcases List.mem_iff_get.mp htL with ⟨⟨m, hm⟩, rfl⟩
      have hmS : m < S.card := by omega
      have hget_eq : L.get ⟨m, hm⟩ = getL m hmS := rfl
      rw [hget_eq] at ht1 ht2
      have hkm : k.1 < m := by
        by_contra hle
        push_neg at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact lt_irrefl _ ht1
        · exact not_lt.mpr (hL_mono m k.1 hmS (by omega) hgt).le ht1
      have hmk : m < k.1 + 1 := by
        by_contra hle
        push_neg at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact lt_irrefl _ ht2
        · exact not_lt.mpr (hL_mono (k.1 + 1) m (by omega) hmS hgt).le ht2
      omega
    · rintro ⟨⟨p, hp, q, hq, hpq, -, hopen, rfl⟩, hsub⟩
      have hpL : p ∈ (lineOf n i j : Set ℂ) := hsub (left_mem_segment ℝ p q)
      have hqL : q ∈ (lineOf n i j : Set ℂ) := hsub (right_mem_segment ℝ p q)
      rw [← hγ_range] at hpL hqL
      rcases hpL with ⟨t₁, rfl⟩
      rcases hqL with ⟨t₂, rfl⟩
      have ht12 : t₁ ≠ t₂ := fun h => hpq (congr_arg γ h)
      have hmain : ∀ {a b : ℝ}, γ a ∈ nodes n → γ b ∈ nodes n → a < b →
          (∀ z ∈ nodes n, z ∉ openSegment ℝ (γ a) (γ b)) →
          segment ℝ (γ a) (γ b) ∈ Set.range segOf := by
        intro a b ha hb hab hno
        have haL : a ∈ L := (hL_mem a).mpr ((Set.Finite.mem_toFinset hT_fin).mpr ha)
        have hbL : b ∈ L := (hL_mem b).mpr ((Set.Finite.mem_toFinset hT_fin).mpr hb)
        rcases List.mem_iff_get.mp haL with ⟨⟨ia, hia⟩, rfl⟩
        rcases List.mem_iff_get.mp hbL with ⟨⟨ib, hib⟩, rfl⟩
        have hiaS : ia < S.card := by omega
        have hibS : ib < S.card := by omega
        have ha_eq : L.get ⟨ia, hia⟩ = getL ia hiaS := rfl
        have hb_eq : L.get ⟨ib, hib⟩ = getL ib hibS := rfl
        rw [ha_eq, hb_eq] at hab hno ⊢
        have hiab : ia < ib := by
          by_contra hle
          push_neg at hle
          rcases eq_or_lt_of_le hle with rfl | hgt
          · exact lt_irrefl _ hab
          · exact not_lt.mpr (hL_mono ib ia hibS hiaS hgt).le hab
        have hib_eq : ib = ia + 1 := by
          by_contra hne
          have hlt1 : ia < ia + 1 := Nat.lt_succ_self ia
          have hlt2 : ia + 1 < ib := by omega
          have hm_mem : γ (getL (ia + 1) (by omega)) ∈ nodes n :=
            (Set.Finite.mem_toFinset hT_fin).mp (hgetL_mem (ia + 1) (by omega))
          have hm_open : γ (getL (ia + 1) (by omega)) ∈
              openSegment ℝ (γ (getL ia hiaS)) (γ (getL ib hibS)) := by
            rw [openSegment_lineParam hab]
            exact ⟨getL (ia + 1) (by omega),
              ⟨hL_mono ia (ia + 1) hiaS (by omega) hlt1,
               hL_mono (ia + 1) ib (by omega) hibS hlt2⟩, rfl⟩
          exact hno _ hm_mem hm_open
        subst hib_eq
        exact ⟨⟨ia, by omega⟩, rfl⟩
      rcases lt_or_gt_of_ne ht12 with hlt | hgt
      · exact hmain hp hq hlt hopen
      · rw [segment_symm]
        exact hmain hq hp hgt (fun z hz h => hopen z hz (by rwa [openSegment_symm]))
  rw [← hseg_range, Set.ncard_range_of_injective hseg_inj, Nat.card_eq_fintype_card,
    Fintype.card_fin, hT_card]

/-! ### Part 4: Counting lines and non-vertex nodes on each line -/

def offDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

lemma card_offDiag (n : ℕ) : (offDiag n).card = n * (n - 1) := by
  have h : offDiag n = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp [offDiag, Finset.mem_offDiag]
  rw [h, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)

noncomputable def linesFinset (n : ℕ) : Finset (AffineSubspace ℝ ℂ) :=
  (offDiag n).image (fun p => lineOf n p.1 p.2)

lemma coe_linesFinset (n : ℕ) : (linesFinset n : Set (AffineSubspace ℝ ℂ)) = lines n := by
  ext L
  simp only [linesFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe, offDiag,
    Finset.mem_filter, Finset.mem_univ, true_and, lines, Set.mem_setOf_eq, lineOf]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩; exact ⟨i, j, hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩; exact ⟨⟨i, j⟩, hij, rfl⟩

lemma two_mul_card_linesFinset (n : ℕ) : 2 * (linesFinset n).card = n * (n - 1) := by
  have hsum : (offDiag n).card = ∑ L ∈ linesFinset n,
      ((offDiag n).filter (fun p : Fin n × Fin n => lineOf n p.1 p.2 = L)).card :=
    Finset.card_eq_sum_card_image (fun p : Fin n × Fin n => lineOf n p.1 p.2) (offDiag n)
  have hfiber : ∀ L ∈ linesFinset n,
      ((offDiag n).filter (fun p : Fin n × Fin n => lineOf n p.1 p.2 = L)).card = 2 := by
    intro L hL
    change L ∈ (offDiag n).image (fun p : Fin n × Fin n => lineOf n p.1 p.2) at hL
    rcases Finset.mem_image.mp hL with ⟨⟨i, j⟩, hij, rfl⟩
    simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have heq : (offDiag n).filter (fun p : Fin n × Fin n => lineOf n p.1 p.2 = lineOf n i j) =
        {(i, j), (j, i)} := by
      ext ⟨k, l⟩
      simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hkl, hline⟩
        exact (lineOf_eq_iff hkl hij).mp hline
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, rfl⟩
        · exact ⟨hij.symm, lineOf_symm n _ _⟩
    rw [heq, Finset.card_pair]
    intro h
    exact hij (Prod.mk.inj h).1
  rw [card_offDiag] at hsum
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
  linarith

lemma add_mod_eq_cases {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

def goodOrdered (n : ℕ) (i j : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p =>
    p.1 ≠ p.2 ∧ p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j ∧
      ((p.1 : ℕ) + (p.2 : ℕ)) % n ≠ ((i : ℕ) + (j : ℕ)) % n)

lemma card_goodOrdered {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (goodOrdered n i j).card = (n - 3) * (n - 3) := by
  obtain ⟨m, hm⟩ := hodd
  have hn_pos : 0 < n := by omega
  -- Unique k₀ with 2 * k₀ ≡ i + j (mod n)
  set r := ((i : ℕ) + (j : ℕ)) % n
  have hrlt : r < n := Nat.mod_lt _ hn_pos
  let k₀val : ℕ := if r % 2 = 0 then r / 2 else r / 2 + m + 1
  have hk₀lt : k₀val < n := by
    simp only [k₀val]
    split_ifs <;> omega
  let k₀ : Fin n := ⟨k₀val, hk₀lt⟩
  have hk₀_mod : (2 * (k₀ : ℕ)) % n = r := by
    simp only [k₀, k₀val]
    split_ifs with h
    · have : 2 * (r / 2) = r := by omega
      rw [this, Nat.mod_eq_of_lt hrlt]
    · have : 2 * (r / 2 + m + 1) = r + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
  have hk₀_uniq : ∀ k : Fin n, (2 * (k : ℕ)) % n = r → k = k₀ := by
    intro k hk
    apply Fin.ext
    have h1 : (2 * (k : ℕ)) % n = (2 * (k₀ : ℕ)) % n := hk.trans hk₀_mod.symm
    rw [two_mul, two_mul, add_mod_eq_cases k.isLt k.isLt, add_mod_eq_cases k₀.isLt k₀.isLt] at h1
    have hlt1 : (k : ℕ) < n := k.isLt
    have hlt2 : (k₀ : ℕ) < n := k₀.isLt
    split_ifs at h1 <;> omega
  have hk₀_ne_i : k₀ ≠ i := by
    intro h
    have h1 : (2 * (i : ℕ)) % n = r := by rw [← h]; exact hk₀_mod
    rw [show r = ((i : ℕ) + (j : ℕ)) % n from rfl, two_mul,
      add_mod_eq_cases i.isLt i.isLt, add_mod_eq_cases i.isLt j.isLt] at h1
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    exact hij (Fin.ext (by split_ifs at h1 <;> omega))
  have hk₀_ne_j : k₀ ≠ j := by
    intro h
    have h1 : (2 * (j : ℕ)) % n = r := by rw [← h]; exact hk₀_mod
    rw [show r = ((i : ℕ) + (j : ℕ)) % n from rfl, two_mul,
      add_mod_eq_cases j.isLt j.isLt, add_mod_eq_cases i.isLt j.isLt] at h1
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    exact hij (Fin.ext (by split_ifs at h1 <;> omega))
  -- Fiber sum over the first coordinate k
  set K : Finset (Fin n) := Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)
  have hK_card : K.card = n - 2 := by
    have hcompl : K = Finset.univ \ {i, j} := by
      ext k; simp [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  have hsum : (goodOrdered n i j).card =
      ∑ k ∈ K, (Finset.univ.filter (fun l : Fin n =>
        l ≠ k ∧ l ≠ i ∧ l ≠ j ∧ ((k : ℕ) + (l : ℕ)) % n ≠ r)).card := by
    have hmap : (goodOrdered n i j).card =
        ∑ k ∈ K, ((goodOrdered n i j).filter (fun p : Fin n × Fin n => p.1 = k)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
      intro p hp
      simp only [Finset.mem_coe, goodOrdered, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, K, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.2.1, hp.2.2.1⟩
    rw [hmap]
    refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [goodOrdered, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨h1, -, -, h4, h5, h6⟩, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1.symm, h4, h5, h6⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      refine ⟨(k, l), ?_, rfl⟩
      simp only [goodOrdered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hl.1.symm, hk.1, hk.2, hl.2.1, hl.2.2.1, hl.2.2.2⟩, trivial⟩
  -- Compute each fiber size
  have hfib : ∀ k ∈ K,
      (Finset.univ.filter (fun l : Fin n =>
        l ≠ k ∧ l ≠ i ∧ l ≠ j ∧ ((k : ℕ) + (l : ℕ)) % n ≠ r)).card =
      if k = k₀ then n - 3 else n - 4 := by
    intro k hk
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    let lkval : ℕ := if (k : ℕ) ≤ r then r - (k : ℕ) else r + n - (k : ℕ)
    have hlklt : lkval < n := by
      have hklt := k.isLt
      simp only [lkval]
      split_ifs <;> omega
    let lk : Fin n := ⟨lkval, hlklt⟩
    have hlk_iff : ∀ l : Fin n, ((k : ℕ) + (l : ℕ)) % n = r ↔ l = lk := by
      intro l
      rw [add_mod_eq_cases k.isLt l.isLt, Fin.ext_iff]
      change (if (k : ℕ) + (l : ℕ) < n then (k : ℕ) + (l : ℕ) else (k : ℕ) + (l : ℕ) - n) = r ↔
        (l : ℕ) = lkval
      have hl := l.isLt; have hklt := k.isLt
      simp only [lkval]
      split_ifs <;> omega
    have hlk_ne_i : lk ≠ i := by
      intro h
      have hmod : ((k : ℕ) + (i : ℕ)) % n = ((i : ℕ) + (j : ℕ)) % n := (hlk_iff i).mpr h.symm
      rw [add_mod_eq_cases k.isLt i.isLt, add_mod_eq_cases i.isLt j.isLt] at hmod
      have hi := i.isLt; have hj := j.isLt; have hklt := k.isLt
      exact hk.2 (Fin.ext (by split_ifs at hmod <;> omega))
    have hlk_ne_j : lk ≠ j := by
      intro h
      have hmod : ((k : ℕ) + (j : ℕ)) % n = ((i : ℕ) + (j : ℕ)) % n := (hlk_iff j).mpr h.symm
      rw [add_mod_eq_cases k.isLt j.isLt, add_mod_eq_cases i.isLt j.isLt] at hmod
      have hi := i.isLt; have hj := j.isLt; have hklt := k.isLt
      exact hk.1 (Fin.ext (by split_ifs at hmod <;> omega))
    have hfilt : Finset.univ.filter (fun l : Fin n =>
        l ≠ k ∧ l ≠ i ∧ l ≠ j ∧ ((k : ℕ) + (l : ℕ)) % n ≠ r) =
        Finset.univ \ ({k, i, j, lk} : Finset (Fin n)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq, hlk_iff]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    split_ifs with hkk₀
    · subst hkk₀
      have hlk_eq : lk = k₀ := ((hlk_iff k₀).mp (by
        have : (k₀ : ℕ) + (k₀ : ℕ) = 2 * (k₀ : ℕ) := by ring
        rw [this]; exact hk₀_mod)).symm
      have hset : ({k₀, i, j, lk} : Finset (Fin n)) = {k₀, i, j} := by
        rw [hlk_eq]; ext x; simp; tauto
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair hij]
      simp [hk₀_ne_i, hk₀_ne_j]
    · have hlk_ne_k : lk ≠ k := by
        intro h
        have hmod := (hlk_iff k).mpr h.symm
        have : (k : ℕ) + (k : ℕ) = 2 * (k : ℕ) := by ring
        rw [this] at hmod
        exact hkk₀ (hk₀_uniq k hmod)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact hlk_ne_j.symm
      · simp [hij, hlk_ne_i.symm]
      · simp [hk.1, hk.2, hlk_ne_k.symm]
  rw [hsum, Finset.sum_congr rfl hfib]
  have hk₀K : k₀ ∈ K := by simp [K, hk₀_ne_i, hk₀_ne_j]
  rw [← Finset.add_sum_erase _ _ hk₀K]
  simp only [↓reduceIte]
  have herase : ∑ x ∈ K.erase k₀, (if x = k₀ then n - 3 else n - 4) =
      (K.erase k₀).card * (n - 4) := by
    rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx)),
      Finset.sum_const, smul_eq_mul]
  rw [herase, Finset.card_erase_of_mem hk₀K, hK_card]
  rcases eq_or_lt_of_le hn3 with h3 | h4
  · rw [← h3]
  · zify [show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 1 ≤ n - 2 by omega]
    ring

lemma ncard_nodes_on_line {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (nodes n ∩ (lineOf n i j : Set ℂ)).Finite ∧
      2 * (nodes n ∩ (lineOf n i j : Set ℂ)).ncard = 4 + (n - 3) * (n - 3) := by
  have hn0 : n ≠ 0 := by omega
  let nvSet : Set ℂ := (nodes n ∩ (lineOf n i j : Set ℂ)) \ {vertex n i, vertex n j}
  let f : Fin n × Fin n → ℂ := fun p => interPt n i j p.1 p.2
  -- Show f '' (goodOrdered n i j) = nvSet
  have himg : ((goodOrdered n i j).image f : Set ℂ) = nvSet := by
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, goodOrdered, Finset.mem_filter,
      Finset.mem_univ, true_and, nvSet, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨k, l⟩, ⟨hkl, hki, hkj, hli, hlj, hmod⟩, rfl⟩
      have hnp : vertex n i * vertex n j ≠ vertex n k * vertex n l := fun h =>
        hmod ((vertex_mul_eq_iff hn0 i j k l).mp h).symm
      obtain ⟨h1, h2⟩ := interPt_mem_both hij hkl hnp
      have hne : lineOf n i j ≠ lineOf n k l := fun h => by
        rcases (lineOf_eq_iff hij hkl).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hki rfl
        · exact hkj rfl
      refine ⟨⟨Or.inr ⟨lineOf n i j, ⟨i, j, hij, rfl⟩, lineOf n k l, ⟨k, l, hkl, rfl⟩,
        hne, h1, h2⟩, h1⟩, ?_, ?_⟩
      · intro heq
        change interPt n i j k l = vertex n i at heq
        change interPt n i j k l ∈ lineOf n k l at h2
        rw [heq] at h2
        rcases (vertex_mem_lineOf_iff hkl i).mp h2 with rfl | rfl
        · exact hki rfl
        · exact hli rfl
      · intro heq
        change interPt n i j k l = vertex n j at heq
        change interPt n i j k l ∈ lineOf n k l at h2
        rw [heq] at h2
        rcases (vertex_mem_lineOf_iff hkl j).mp h2 with rfl | rfl
        · exact hkj rfl
        · exact hlj rfl
    · rintro ⟨⟨hzn, hzL⟩, hzi, hzj⟩
      have hznv : z ∉ Set.range (vertex n) := by
        rintro ⟨m, rfl⟩
        rcases (vertex_mem_lineOf_iff hij m).mp hzL with rfl | rfl
        · exact hzi rfl
        · exact hzj rfl
      rcases hzn with hvr | ⟨L₁, hL₁, L₂, hL₂, h12, hz1, hz2⟩
      · exact (hznv hvr).elim
      -- By no_triple_concurrency, L = L₁ or L = L₂, so there is L' ≠ L through z
      have hex : ∃ L' ∈ lines n, L' ≠ lineOf n i j ∧ z ∈ L' := by
        by_cases hL1 : L₁ = lineOf n i j
        · exact ⟨L₂, hL₂, fun h => h12 (hL1.trans h.symm), hz2⟩
        · exact ⟨L₁, hL₁, hL1, hz1⟩
      rcases hex with ⟨L', ⟨k, l, hkl, rfl⟩, hne, hz'⟩
      obtain ⟨hnp, hz_eq⟩ := lineOf_inter_eq_interPt hij hkl hne.symm hzL hz'
      have hleft : ∀ {a b : Fin n}, vertex n a ∈ lineOf n a b :=
        fun {_ _} => subset_affineSpan ℝ _ (Set.mem_insert _ _)
      have hright : ∀ {a b : Fin n}, vertex n b ∈ lineOf n a b :=
        fun {_ _} => subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hki : k ≠ i := fun h => hzi (lineOf_inter_subsingleton ⟨i, j, hij, rfl⟩
        ⟨k, l, hkl, rfl⟩ hne.symm hzL hz' hleft (by rw [← h]; exact hleft))
      have hkj : k ≠ j := fun h => hzj (lineOf_inter_subsingleton ⟨i, j, hij, rfl⟩
        ⟨k, l, hkl, rfl⟩ hne.symm hzL hz' hright (by rw [← h]; exact hleft))
      have hli : l ≠ i := fun h => hzi (lineOf_inter_subsingleton ⟨i, j, hij, rfl⟩
        ⟨k, l, hkl, rfl⟩ hne.symm hzL hz' hleft (by rw [← h]; exact hright))
      have hlj : l ≠ j := fun h => hzj (lineOf_inter_subsingleton ⟨i, j, hij, rfl⟩
        ⟨k, l, hkl, rfl⟩ hne.symm hzL hz' hright (by rw [← h]; exact hright))
      have hmod : ((k : ℕ) + (l : ℕ)) % n ≠ ((i : ℕ) + (j : ℕ)) % n := fun h =>
        hnp ((vertex_mul_eq_iff hn0 i j k l).mpr h.symm)
      exact ⟨(k, l), ⟨hkl, hki, hkj, hli, hlj, hmod⟩, hz_eq.symm⟩
  -- Each z ∈ (goodOrdered n i j).image f has exactly 2 preimages: (k, l) and (l, k)
  have h2card : 2 * ((goodOrdered n i j).image f).card = (goodOrdered n i j).card := by
    have hsum : (goodOrdered n i j).card =
        ∑ z ∈ (goodOrdered n i j).image f, ((goodOrdered n i j).filter (fun p => f p = z)).card :=
      Finset.card_eq_sum_card_image f (goodOrdered n i j)
    have hfib : ∀ z ∈ (goodOrdered n i j).image f,
        ((goodOrdered n i j).filter (fun p => f p = z)).card = 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨k, l⟩, hkl_mem, rfl⟩
      have hkl_m := hkl_mem
      simp only [goodOrdered, Finset.mem_filter, Finset.mem_univ, true_and] at hkl_m
      rcases hkl_m with ⟨hkl, hki, hkj, hli, hlj, hmod⟩
      have hnp : vertex n i * vertex n j ≠ vertex n k * vertex n l := fun h =>
        hmod ((vertex_mul_eq_iff hn0 i j k l).mp h).symm
      obtain ⟨hzL, hzL'⟩ := interPt_mem_both hij hkl hnp
      have hz_nv : f (k, l) ∉ Set.range (vertex n) := by
        rintro ⟨m, hm⟩
        have hm1 : vertex n m ∈ lineOf n i j := hm.symm ▸ hzL
        have hm2 : vertex n m ∈ lineOf n k l := hm.symm ▸ hzL'
        rcases (vertex_mem_lineOf_iff hij m).mp hm1 with rfl | rfl <;>
        rcases (vertex_mem_lineOf_iff hkl m).mp hm2 with rfl | rfl
        · exact hki rfl
        · exact hli rfl
        · exact hkj rfl
        · exact hlj rfl
      have hEq : (goodOrdered n i j).filter (fun p => f p = f (k, l)) = {(k, l), (l, k)} := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hrs_mem, heq⟩
          have hrs_m := hrs_mem
          simp only [goodOrdered, Finset.mem_filter, Finset.mem_univ, true_and] at hrs_m
          rcases hrs_m with ⟨hrs, hri, hrj, hsi, hsj, hmod'⟩
          have hnp' : vertex n i * vertex n j ≠ vertex n r * vertex n s := fun h =>
            hmod' ((vertex_mul_eq_iff hn0 i j r s).mp h).symm
          obtain ⟨-, hzL''⟩ := interPt_mem_both hij hrs hnp'
          rw [show interPt n i j r s = f (k, l) from heq] at hzL''
          have hL_ne_L' : lineOf n i j ≠ lineOf n k l := fun h => by
            rcases (lineOf_eq_iff hij hkl).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hki rfl
            · exact hkj rfl
          have hL_ne_L'' : lineOf n i j ≠ lineOf n r s := fun h => by
            rcases (lineOf_eq_iff hij hrs).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hri rfl
            · exact hrj rfl
          have hL'_eq : lineOf n r s = lineOf n k l := by
            by_contra hne
            exact hz_nv (no_triple_concurrency hodd
              ⟨i, j, hij, rfl⟩ ⟨k, l, hkl, rfl⟩ ⟨r, s, hrs, rfl⟩
              hL_ne_L' hL_ne_L'' (Ne.symm hne) hzL hzL' hzL'')
          exact (lineOf_eq_iff hrs hkl).mp hL'_eq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hkl_mem, rfl⟩
          · refine ⟨?_, interPt_symm_right n i j _ _⟩
            simp only [goodOrdered, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hkl.symm, hli, hlj, hki, hkj, by rwa [add_comm]⟩
      rw [hEq, Finset.card_pair]
      intro h; exact hkl (Prod.mk.inj h).1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  -- Combine {v_i, v_j} and nvSet
  have hsub : ({vertex n i, vertex n j} : Set ℂ) ⊆ nodes n ∩ (lineOf n i j : Set ℂ) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨Or.inl ⟨i, rfl⟩, subset_affineSpan ℝ _ (by simp)⟩
    · exact ⟨Or.inl ⟨j, rfl⟩, subset_affineSpan ℝ _ (by simp)⟩
  have hunion : nodes n ∩ (lineOf n i j : Set ℂ) = {vertex n i, vertex n j} ∪ nvSet :=
    (Set.union_sdiff_cancel hsub).symm
  have hnv_fin : nvSet.Finite := by rw [← himg]; exact Finset.finite_toSet _
  have hfin : (nodes n ∩ (lineOf n i j : Set ℂ)).Finite := by
    rw [hunion]
    exact (Set.toFinite _).union hnv_fin
  refine ⟨hfin, ?_⟩
  have hdisj_u : Disjoint ({vertex n i, vertex n j} : Set ℂ) nvSet :=
    disjoint_sdiff_self_right
  have hcard_union : (nodes n ∩ (lineOf n i j : Set ℂ)).ncard =
      ({vertex n i, vertex n j} : Set ℂ).ncard + nvSet.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj_u (Set.toFinite _) hnv_fin]
  have hpair_card : ({vertex n i, vertex n j} : Set ℂ).ncard = 2 :=
    Set.ncard_pair (fun h => hij (vertex_injective h))
  have hnv_card : nvSet.ncard = ((goodOrdered n i j).image f).card := by
    rw [← himg, Set.ncard_coe_finset]
  rw [hcard_union, hpair_card, hnv_card, mul_add, h2card, card_goodOrdered hodd hn3 hij]

/-! ### Part 5: Final assembly -/

theorem main_proof :
    ∀ n : ℕ, Odd n →
      (a n : ℚ) = ((n : ℚ) ^ 4 - 7 * (n : ℚ) ^ 3 + 17 * (n : ℚ) ^ 2 - 11 * (n : ℚ)) / 4 := by
  intro n hodd
  rcases hodd with ⟨m, rfl⟩
  cases m with
  | zero =>
    change (a 1 : ℚ) = ((1 : ℚ) ^ 4 - 7 * (1 : ℚ) ^ 3 + 17 * (1 : ℚ) ^ 2 - 11 * (1 : ℚ)) / 4
    have hlines : lines 1 = ∅ := by
      ext L
      simp only [lines, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, j, hij, -⟩
      exact hij (Subsingleton.elim i j)
    have hedges : edges 1 = ∅ := by
      rw [edges_eq_biUnion_edgesOn, hlines]
      simp
    simp only [a, hedges, Set.ncard_empty, Nat.cast_zero]
    norm_num
  | succ k =>
    set N := 2 * (k + 1) + 1
    have hoddN : Odd N := ⟨k + 1, rfl⟩
    have hN3 : 3 ≤ N := by omega
    have hsum_edges : (edges N).ncard = ∑ L ∈ linesFinset N, (edgesOn N L).ncard := by
      have hunion : edges N = ⋃ L ∈ (linesFinset N : Set (AffineSubspace ℝ ℂ)), edgesOn N L := by
        rw [coe_linesFinset, edges_eq_biUnion_edgesOn]
      have hfin_on : ∀ L ∈ linesFinset N, (edgesOn N L).Finite := by
        intro L hL
        have hL' : L ∈ lines N := by rw [← coe_linesFinset]; exact hL
        rcases hL' with ⟨i, j, hij, rfl⟩
        have hnodes_fin := (ncard_nodes_on_line hoddN hN3 hij).1
        -- edgesOn N L is finite because its ncard = ... actually prove finiteness via Finset.image!
        have hsub : edgesOn N (lineOf N i j) ⊆
            (fun p : ℂ × ℂ => segment ℝ p.1 p.2) ''
              ((nodes N ∩ (lineOf N i j : Set ℂ)) ×ˢ (nodes N ∩ (lineOf N i j : Set ℂ))) := by
          intro s hs
          rcases hs with ⟨⟨p, hp, q, hq, -, -, -, rfl⟩, hsubL⟩
          exact ⟨(p, q), ⟨⟨hp, hsubL (left_mem_segment ℝ p q)⟩,
            ⟨hq, hsubL (right_mem_segment ℝ p q)⟩⟩, rfl⟩
        exact ((hnodes_fin.prod hnodes_fin).image _).subset hsub
      -- Induction on a Finset of lines using pairwise disjointness
      have hbiUnion_ncard : ∀ (F : Finset (AffineSubspace ℝ ℂ)),
          (∀ L ∈ F, L ∈ lines N) → (∀ L ∈ F, (edgesOn N L).Finite) →
          (⋃ L ∈ (F : Set (AffineSubspace ℝ ℂ)), edgesOn N L).ncard =
            ∑ L ∈ F, (edgesOn N L).ncard := by
        intro F
        induction F using Finset.cons_induction with
        | empty => simp
        | cons L F hLF ih =>
          intro hmem hfin
          rw [Finset.coe_cons, Set.biUnion_insert, Finset.sum_cons]
          have hdisj : Disjoint (edgesOn N L) (⋃ L' ∈ (F : Set (AffineSubspace ℝ ℂ)), edgesOn N L') := by
            rw [Set.disjoint_iUnion₂_right]
            intro L' hL'
            exact edgesOn_disjoint (hmem L (Finset.mem_cons_self L F))
              (hmem L' (Finset.mem_cons_of_mem hL'))
              (fun h => hLF (h ▸ hL'))
          have hfinU : (⋃ L' ∈ (F : Set (AffineSubspace ℝ ℂ)), edgesOn N L').Finite :=
            F.finite_toSet.biUnion (fun L' hL' => hfin L' (Finset.mem_cons_of_mem hL'))
          rw [Set.ncard_union_eq hdisj (hfin L (Finset.mem_cons_self L F)) hfinU,
            ih (fun L' hL' => hmem L' (Finset.mem_cons_of_mem hL'))
               (fun L' hL' => hfin L' (Finset.mem_cons_of_mem hL'))]
      rw [hunion]
      exact hbiUnion_ncard (linesFinset N) (fun L hL => by rwa [← coe_linesFinset]) hfin_on
    -- Every line L ∈ linesFinset N satisfies 2 * (edgesOn N L).ncard = 2 + (N - 3) * (N - 3)
    have hper_line : ∀ L ∈ linesFinset N,
        2 * (edgesOn N L).ncard = 2 + (N - 3) * (N - 3) := by
      intro L hL
      have hL' : L ∈ lines N := by rwa [← coe_linesFinset]
      rcases hL' with ⟨i, j, hij, rfl⟩
      obtain ⟨hfin, h2nodes⟩ := ncard_nodes_on_line hoddN hN3 hij
      have hedg := ncard_edgesOn hij hfin
      change 2 * (edgesOn N (lineOf N i j)).ncard = 2 + (N - 3) * (N - 3)
      omega
    have h4a : 4 * a N = N * (N - 1) * (2 + (N - 3) * (N - 3)) := by
      have h2a : 2 * a N = (linesFinset N).card * (2 + (N - 3) * (N - 3)) := by
        unfold a
        rw [hsum_edges, Finset.mul_sum, Finset.sum_congr rfl hper_line, Finset.sum_const,
          smul_eq_mul]
      calc
        4 * a N = 2 * (2 * a N) := by ring
        _ = 2 * ((linesFinset N).card * (2 + (N - 3) * (N - 3))) := by rw [h2a]
        _ = (2 * (linesFinset N).card) * (2 + (N - 3) * (N - 3)) := by ring
        _ = N * (N - 1) * (2 + (N - 3) * (N - 3)) := by rw [two_mul_card_linesFinset]
    have h4aQ : (4 : ℚ) * (a N : ℚ) =
        (N : ℚ) * ((N : ℚ) - 1) * (2 + ((N : ℚ) - 3) * ((N : ℚ) - 3)) := by
      have hcast : ((4 * a N : ℕ) : ℚ) = ((N * (N - 1) * (2 + (N - 3) * (N - 3)) : ℕ) : ℚ) :=
        congr_arg Nat.cast h4a
      push_cast [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub hN3] at hcast
      exact hcast
    linarith

end OMA.A344899Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a344899.main :=
  OMA.A344899Proof.main_proof
