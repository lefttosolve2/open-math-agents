import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

/-!
# Constructive power-branch transformation for Erdos7.erdos_7.R3.H4

This proves the second part of Theorem 3.2 of Harrington, Sun, and Wong,
*Covering systems with odd moduli* (arXiv:2104.00602).

Given `FiberData p` (base family `B` and fiber families `L ξ` with odd moduli `> 1` coprime to `p`
such that `B ∪ L ξ` covers `ℤ` for every `2 ≤ ξ < p`), pick a fresh odd prime `q` larger than
`2 * p * (∏ c ∈ B, c.1) * (∏ ξ, ∏ c ∈ L ξ, c.1)` and assemble four pairwise modulus-disjoint
families:
1. `C₁ = B` (moduli coprime to `p` and `q`),
2. `C₂ = { (p^(i+1), p^i) | 0 ≤ i < q - 1 }`,
3. `C₃ = { (p^(i+1) * m, CRT(ξ * p^i mod p^(i+1), r mod m)) | 0 ≤ i < q - 1, 2 ≤ ξ < p, (m, r) ∈ L ξ }`,
4. `C₄ = { (p^i * q, CRT(0 mod p^i, i mod q)) | 0 ≤ i < q }`.

Every integer `z` with `p^(q-1) ∣ z` is covered by `C₄`; otherwise `v_p(z) = i < q - 1` and
`z / p^i mod p` is either `1` (covered by `C₂`) or `ξ ≥ 2` (covered by `C₁ ∪ C₃` via `FiberData`).
-/

namespace OMA.P_Erdos7_erdos_7_R3_H4

private def crt (m₁ m₂ : ℕ) (r₁ r₂ : ℤ) : ℤ :=
  r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)

private lemma crt_dvd_left {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) (r₁ r₂ : ℤ) :
    (m₁ : ℤ) ∣ crt m₁ m₂ r₁ r₂ - r₁ := by
  have hbez : (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 := by
    have := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this.symm
  refine ⟨(r₂ - r₁) * Nat.gcdA m₁ m₂, ?_⟩
  have h1 : (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 - (m₁ : ℤ) * Nat.gcdA m₁ m₂ := by linarith
  dsimp only [crt]
  rw [h1]
  ring

private lemma crt_dvd_right {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) (r₁ r₂ : ℤ) :
    (m₂ : ℤ) ∣ crt m₁ m₂ r₁ r₂ - r₂ := by
  have hbez : (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 := by
    have := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this.symm
  refine ⟨(r₁ - r₂) * Nat.gcdB m₁ m₂, ?_⟩
  have h1 : (m₁ : ℤ) * Nat.gcdA m₁ m₂ = 1 - (m₂ : ℤ) * Nat.gcdB m₁ m₂ := by linarith
  dsimp only [crt]
  rw [h1]
  ring

private lemma crt_combine {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {z r₁ r₂ : ℤ}
    (h1 : (m₁ : ℤ) ∣ z - r₁) (h2 : (m₂ : ℤ) ∣ z - r₂) :
    ((m₁ * m₂ : ℕ) : ℤ) ∣ z - crt m₁ m₂ r₁ r₂ := by
  have h1' : (m₁ : ℤ) ∣ z - crt m₁ m₂ r₁ r₂ := by
    have heq : z - crt m₁ m₂ r₁ r₂ = (z - r₁) - (crt m₁ m₂ r₁ r₂ - r₁) := by ring
    rw [heq]
    exact dvd_sub h1 (crt_dvd_left hcop r₁ r₂)
  have h2' : (m₂ : ℤ) ∣ z - crt m₁ m₂ r₁ r₂ := by
    have heq : z - crt m₁ m₂ r₁ r₂ = (z - r₂) - (crt m₁ m₂ r₁ r₂ - r₂) := by ring
    rw [heq]
    exact dvd_sub h2 (crt_dvd_right hcop r₁ r₂)
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h1' h2'

private lemma exists_max_pow_dvd {p : ℕ} (k : ℕ) (z : ℤ) (hnd : ¬ ((p ^ k : ℕ) : ℤ) ∣ z) :
    ∃ i < k, ((p ^ i : ℕ) : ℤ) ∣ z ∧ ¬ ((p ^ (i + 1) : ℕ) : ℤ) ∣ z := by
  induction k with
  | zero =>
    exfalso
    apply hnd
    simp
  | succ n ih =>
    by_cases h : ((p ^ n : ℕ) : ℤ) ∣ z
    · exact ⟨n, Nat.lt_succ_self n, h, hnd⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

private lemma pow_mul_eq_imp {p a b m₁ m₂ : ℕ} (hp : p.Prime)
    (hm₁ : ¬ p ∣ m₁) (hm₂ : ¬ p ∣ m₂) (heq : p ^ a * m₁ = p ^ b * m₂) :
    a = b ∧ m₁ = m₂ := by
  have hp_pos : 0 < p := hp.pos
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : p ^ b = p ^ a * p ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hpow, mul_assoc] at heq
      have hcancel : m₁ = p ^ (b - a) * m₂ := Nat.mul_left_cancel (pow_pos hp_pos a) heq
      have hpd : p ∣ p ^ (b - a) := dvd_pow_self p (by omega)
      exact hm₁ (hcancel ▸ dvd_mul_of_dvd_left hpd m₂)
    · have hpow : p ^ a = p ^ b * p ^ (a - b) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow, mul_assoc] at heq
      have hcancel : p ^ (a - b) * m₁ = m₂ := Nat.mul_left_cancel (pow_pos hp_pos b) heq
      have hpd : p ∣ p ^ (a - b) := dvd_pow_self p (by omega)
      exact hm₂ (hcancel ▸ dvd_mul_of_dvd_left hpd m₁)
  subst hab
  exact ⟨rfl, Nat.mul_left_cancel (pow_pos hp_pos a) heq⟩

private lemma not_dvd_pow_of_not_dvd {q p k : ℕ} (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ q ∣ p ^ k := fun h => hqp (hq.dvd_of_dvd_pow h)

end OMA.P_Erdos7_erdos_7_R3_H4

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4 := by
  classical
  unfold OMA.R_Erdos7_erdos_7_R3.H4
  dsimp only
  intro p ⟨B, L, hp, hp3, hB, hL, hcov, hBuniq, hLuniq⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_pos : 0 < p := hp.pos
  -- Choose a fresh odd prime `q` larger than `2 * p * (∏ B) * (∏ L)`
  let PB : ℕ := ∏ c ∈ B, c.1
  let PL : ℕ := ∏ ξ : Fin p, ∏ c ∈ L ξ, c.1
  let P : ℕ := 2 * p * PB * PL
  have hPB_pos : 0 < PB := Finset.prod_pos fun c hc => by have := (hB c hc).1; omega
  have hPL_pos : 0 < PL := Finset.prod_pos fun ξ _ =>
    Finset.prod_pos fun c hc => by have := (hL ξ c hc).1; omega
  have hP_pos : 0 < P := by positivity
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (P + 1)
  have hP_lt_q : P < q := by omega
  have hq3 : 3 ≤ q := by
    have : 2 * p ≤ P := by
      have h1 : 1 ≤ PB * PL := Nat.mul_pos hPB_pos hPL_pos
      have : 2 * p * 1 ≤ 2 * p * (PB * PL) := Nat.mul_le_mul_left (2 * p) h1
      dsimp only [P]
      linarith
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hqp : ¬ q ∣ p := by
    apply Nat.not_dvd_of_pos_of_lt hp_pos
    have : p ∣ P := by
      dsimp only [P]
      exact ⟨2 * PB * PL, by ring⟩
    exact lt_of_le_of_lt (Nat.le_of_dvd hP_pos this) hP_lt_q
  have hqB : ∀ c ∈ B, ¬ q ∣ c.1 := by
    intro c hc
    have hpos : 0 < c.1 := by have := (hB c hc).1; omega
    have hdvd : c.1 ∣ P := by
      have h1 : c.1 ∣ PB := Finset.dvd_prod_of_mem (fun x : ℕ × ℤ => x.1) hc
      dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 (2 * p)) PL
    exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt (Nat.le_of_dvd hP_pos hdvd) hP_lt_q)
  have hqL : ∀ ξ : Fin p, ∀ c ∈ L ξ, ¬ q ∣ c.1 := by
    intro ξ c hc
    have hpos : 0 < c.1 := by have := (hL ξ c hc).1; omega
    have hdvd : c.1 ∣ P := by
      have h1 : c.1 ∣ ∏ x ∈ L ξ, x.1 := Finset.dvd_prod_of_mem (fun x : ℕ × ℤ => x.1) hc
      have h2 : (∏ x ∈ L ξ, x.1) ∣ PL := Finset.dvd_prod_of_mem (fun η => ∏ x ∈ L η, x.1) (Finset.mem_univ ξ)
      dsimp only [P]
      exact dvd_mul_of_dvd_right (dvd_trans h1 h2) (2 * p * PB)
    exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt (Nat.le_of_dvd hP_pos hdvd) hP_lt_q)
  -- Assemble the 4 families of `(modulus, residue)` pairs
  let C₁ : Finset (ℕ × ℤ) := B
  let C₂ : Finset (ℕ × ℤ) := (Finset.range (q - 1)).image fun (i : ℕ) => (p ^ (i + 1), ((p : ℤ) ^ i))
  let C₃ : Finset (ℕ × ℤ) :=
    (Finset.range (q - 1)).biUnion fun (i : ℕ) =>
      (Finset.univ.filter fun ξ : Fin p => 2 ≤ ξ.val).biUnion fun ξ =>
        (L ξ).image fun c =>
          (p ^ (i + 1) * c.1, OMA.P_Erdos7_erdos_7_R3_H4.crt (p ^ (i + 1)) c.1 ((ξ.val : ℤ) * ((p : ℤ) ^ i)) c.2)
  let C₄ : Finset (ℕ × ℤ) :=
    (Finset.range q).image fun (i : ℕ) =>
      (p ^ i * q, OMA.P_Erdos7_erdos_7_R3_H4.crt (p ^ i) q 0 (i : ℤ))
  let C : Finset (ℕ × ℤ) := C₁ ∪ C₂ ∪ C₃ ∪ C₄
  -- Helper divisibility characterizations for each family
  have hC₁_props : ∀ x ∈ C₁, 1 < x.1 ∧ Odd x.1 ∧ ¬ p ∣ x.1 ∧ ¬ q ∣ x.1 := fun x hx =>
    ⟨(hB x hx).1, (hB x hx).2.1, (hB x hx).2.2, hqB x hx⟩
  have hC₂_props : ∀ x ∈ C₂, 1 < x.1 ∧ Odd x.1 ∧ p ∣ x.1 ∧ ¬ q ∣ x.1 ∧
      ∀ m : ℕ, 1 < m → ¬ p ∣ m → ¬ m ∣ x.1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, hp_odd.pow, dvd_pow_self p (Nat.succ_ne_zero i),
      OMA.P_Erdos7_erdos_7_R3_H4.not_dvd_pow_of_not_dvd hq hqp, ?_⟩
    · have hle : p ^ 1 ≤ p ^ (i + 1) := Nat.pow_le_pow_right hp_pos (by omega)
      rw [pow_one] at hle
      omega
    · intro m hm1 hnpm hmd
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hrp : r ∣ p := hr.dvd_of_dvd_pow (dvd_trans hrm hmd)
      have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      exact hnpm (hr_eq ▸ hrm)
  have hC₃_props : ∀ x ∈ C₃, 1 < x.1 ∧ Odd x.1 ∧ p ∣ x.1 ∧ ¬ q ∣ x.1 ∧
      ∃ m : ℕ, 1 < m ∧ ¬ p ∣ m ∧ m ∣ x.1 := by
    intro x hx
    simp only [C₃, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image] at hx
    obtain ⟨i, _, ξ, _, c, hcL, rfl⟩ := hx
    obtain ⟨hc1, hcodd, hcp⟩ := hL ξ c hcL
    refine ⟨?_, hp_odd.pow.mul hcodd, dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) c.1,
      ?_, c.1, hc1, hcp, dvd_mul_left c.1 _⟩
    · have hp1 : 1 ≤ p ^ (i + 1) := Nat.one_le_pow _ _ hp_pos
      nlinarith
    · intro hqd
      rcases hq.dvd_mul.mp hqd with h1 | h2
      · exact OMA.P_Erdos7_erdos_7_R3_H4.not_dvd_pow_of_not_dvd hq hqp h1
      · exact hqL ξ c hcL h2
  have hC₄_props : ∀ x ∈ C₄, 1 < x.1 ∧ Odd x.1 ∧ q ∣ x.1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, hp_odd.pow.mul hq_odd, dvd_mul_left q _⟩
    have hp1 : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp_pos
    nlinarith
  -- Uniqueness of first coordinate across `C`
  have hC_uniq : ∀ x ∈ C, ∀ y ∈ C, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    simp only [C, Finset.mem_union] at hx hy
    -- Split by membership in C₁, C₂, C₃, C₄
    rcases hx with ((hx1 | hx2) | hx3) | hx4 <;> rcases hy with ((hy1 | hy2) | hy3) | hy4
    · exact hBuniq x hx1 y hy1 hxy
    · exact absurd (hxy ▸ (hC₂_props y hy2).2.2.1) (hC₁_props x hx1).2.2.1
    · exact absurd (hxy ▸ (hC₃_props y hy3).2.2.1) (hC₁_props x hx1).2.2.1
    · exact absurd (hxy ▸ (hC₄_props y hy4).2.2) (hC₁_props x hx1).2.2.2
    · exact absurd (hxy.symm ▸ (hC₂_props x hx2).2.2.1) (hC₁_props y hy1).2.2.1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy2
      have hij : i + 1 = j + 1 := Nat.pow_right_injective (by omega : 2 ≤ p) hxy
      have : i = j := by omega
      subst this; rfl
    · obtain ⟨m, hm1, hnpm, hmd⟩ := (hC₃_props y hy3).2.2.2.2
      exact absurd (hxy.symm ▸ hmd) ((hC₂_props x hx2).2.2.2.2 m hm1 hnpm)
    · exact absurd (hxy ▸ (hC₄_props y hy4).2.2) (hC₂_props x hx2).2.2.2.1
    · exact absurd (hxy.symm ▸ (hC₃_props x hx3).2.2.1) (hC₁_props y hy1).2.2.1
    · obtain ⟨m, hm1, hnpm, hmd⟩ := (hC₃_props x hx3).2.2.2.2
      exact absurd (hxy ▸ hmd) ((hC₂_props y hy2).2.2.2.2 m hm1 hnpm)
    · simp only [C₃, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image] at hx3 hy3
      obtain ⟨i, _, ξ, _, c, hcL, rfl⟩ := hx3
      obtain ⟨j, _, η, _, d, hdL, rfl⟩ := hy3
      obtain ⟨hij, hcd_fst⟩ := OMA.P_Erdos7_erdos_7_R3_H4.pow_mul_eq_imp hp
        (hL ξ c hcL).2.2 (hL η d hdL).2.2 hxy
      have hij' : i = j := by omega
      obtain ⟨hξη, hcd⟩ := hLuniq ξ η c hcL d hdL hcd_fst
      subst hij' hξη hcd
      rfl
    · exact absurd (hxy ▸ (hC₄_props y hy4).2.2) (hC₃_props x hx3).2.2.2.1
    · exact absurd (hxy.symm ▸ (hC₄_props x hx4).2.2) (hC₁_props y hy1).2.2.2
    · exact absurd (hxy.symm ▸ (hC₄_props x hx4).2.2) (hC₂_props y hy2).2.2.2.1
    · exact absurd (hxy.symm ▸ (hC₄_props x hx4).2.2) (hC₃_props y hy3).2.2.2.1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy4
      have hpow : p ^ i = p ^ j := Nat.mul_right_cancel hq.pos hxy
      have hij : i = j := Nat.pow_right_injective (by omega : 2 ≤ p) hpow
      subst hij; rfl
  -- Covering property of `C`
  have hC_cov : ∀ z : ℤ, ∃ x ∈ C, (x.1 : ℤ) ∣ z - x.2 := by
    intro z
    by_cases hdiv : ((p ^ (q - 1) : ℕ) : ℤ) ∣ z
    · -- Covered by `C₄`
      have hq_pos_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
      have hrem_nn : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hq_pos_z.ne'
      have hrem_lt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hq_pos_z
      let i : ℕ := (z % (q : ℤ)).toNat
      have hi_cast : (i : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hi_lt : i < q := by omega
      have hcop : Nat.Coprime (p ^ i) q :=
        (hq.coprime_iff_not_dvd.mpr hqp).symm.pow_left i
      have h1 : ((p ^ i : ℕ) : ℤ) ∣ z - 0 := by
        rw [sub_zero]
        exact dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : i ≤ q - 1))) hdiv
      have h2 : (q : ℤ) ∣ z - (i : ℤ) := by
        rw [hi_cast]
        refine ⟨z / (q : ℤ), ?_⟩
        linarith [Int.emod_add_mul_ediv z (q : ℤ)]
      refine ⟨(p ^ i * q, OMA.P_Erdos7_erdos_7_R3_H4.crt (p ^ i) q 0 (i : ℤ)), ?_,
        OMA.P_Erdos7_erdos_7_R3_H4.crt_combine hcop h1 h2⟩
      simp only [C, C₄, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨i, hi_lt, rfl⟩
    · -- `v_p(z) = i < q - 1`
      obtain ⟨i, hi_lt, hpi_dvd, hpi1_ndvd⟩ :=
        OMA.P_Erdos7_erdos_7_R3_H4.exists_max_pow_dvd (q - 1) z hdiv
      obtain ⟨t, ht⟩ := hpi_dvd
      have hpt_ndvd : ¬ (p : ℤ) ∣ t := by
        intro ⟨s, hs⟩
        apply hpi1_ndvd
        refine ⟨s, ?_⟩
        rw [ht, hs, pow_succ, Nat.cast_mul]
        ring
      have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hrem_nn : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t hp_pos_z.ne'
      have hrem_lt : t % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos t hp_pos_z
      let r : ℕ := (t % (p : ℤ)).toNat
      have hr_cast : (r : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hr_lt : r < p := by omega
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        apply hpt_ndvd
        exact Int.dvd_of_emod_eq_zero (by rw [← hr_cast, hr0]; rfl)
      have hdiv_r : ((p ^ (i + 1) : ℕ) : ℤ) ∣ z - (r : ℤ) * ((p ^ i : ℕ) : ℤ) := by
        refine ⟨t / (p : ℤ), ?_⟩
        have htr : t = (r : ℤ) + (p : ℤ) * (t / (p : ℤ)) := by
          rw [hr_cast]
          linarith [Int.emod_add_mul_ediv t (p : ℤ)]
        calc z - (r : ℤ) * ((p ^ i : ℕ) : ℤ)
            = ((p ^ i : ℕ) : ℤ) * (t - (r : ℤ)) := by rw [ht]; ring
          _ = ((p ^ i : ℕ) : ℤ) * ((p : ℤ) * (t / (p : ℤ))) := by congr 1; linarith
          _ = ((p ^ (i + 1) : ℕ) : ℤ) * (t / (p : ℤ)) := by rw [pow_succ]; push_cast; ring
      by_cases hr1 : r = 1
      · -- Covered by `C₂`
        refine ⟨(p ^ (i + 1), ((p : ℤ) ^ i)), ?_, ?_⟩
        · simp only [C, C₂, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inl (Or.inl (Or.inr ⟨i, hi_lt, rfl⟩))
        · simpa [hr1, Nat.cast_pow] using hdiv_r
      · -- `2 ≤ r < p`: apply `FiberData` at `ξ = ⟨r, hr_lt⟩`
        let ξ : Fin p := ⟨r, hr_lt⟩
        have hξ2 : 2 ≤ ξ.val := by dsimp only [ξ]; omega
        rcases hcov ξ hξ2 z with ⟨c, hcB, hcdiv⟩ | ⟨c, hcL, hcdiv⟩
        · -- Covered by `C₁ = B`
          refine ⟨c, ?_, hcdiv⟩
          simp only [C, C₁, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl hcB))
        · -- Covered by `C₃`
          have hcop : Nat.Coprime (p ^ (i + 1)) c.1 :=
            (hp.coprime_iff_not_dvd.mpr (hL ξ c hcL).2.2).pow_left (i + 1)
          have hdiv_ξ : ((p ^ (i + 1) : ℕ) : ℤ) ∣ z - (ξ.val : ℤ) * ((p : ℤ) ^ i) := by
            simpa [ξ, Nat.cast_pow] using hdiv_r
          refine ⟨(p ^ (i + 1) * c.1,
            OMA.P_Erdos7_erdos_7_R3_H4.crt (p ^ (i + 1)) c.1 ((ξ.val : ℤ) * ((p : ℤ) ^ i)) c.2),
            ?_, OMA.P_Erdos7_erdos_7_R3_H4.crt_combine hcop hdiv_ξ hcdiv⟩
          simp only [C, C₃, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact Or.inl (Or.inr ⟨i, hi_lt, ξ, hξ2, c, hcL, rfl⟩)
  -- Convert `C` with unique moduli into `(S, a)`
  let S : Finset ℕ := C.image Prod.fst
  let a : ℕ → ℤ := fun d => if h : ∃ r : ℤ, (d, r) ∈ C then h.choose else 0
  refine ⟨S, a, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hd
    simp only [C, Finset.mem_union] at hxC
    rcases hxC with ((h1 | h2) | h3) | h4
    · exact ⟨(hC₁_props x h1).1, (hC₁_props x h1).2.1⟩
    · exact ⟨(hC₂_props x h2).1, (hC₂_props x h2).2.1⟩
    · exact ⟨(hC₃_props x h3).1, (hC₃_props x h3).2.1⟩
    · exact ⟨(hC₄_props x h4).1, (hC₄_props x h4).2.1⟩
  · intro z
    obtain ⟨x, hxC, hxdiv⟩ := hC_cov z
    refine ⟨x.1, Finset.mem_image_of_mem Prod.fst hxC, ?_⟩
    have hex : ∃ r : ℤ, (x.1, r) ∈ C := ⟨x.2, hxC⟩
    have ha_eq : a x.1 = x.2 := by
      dsimp only [a]
      rw [dif_pos hex]
      have hmem : (x.1, hex.choose) ∈ C := hex.choose_spec
      exact congrArg Prod.snd (hC_uniq (x.1, hex.choose) hmem x hxC rfl)
    rw [ha_eq]
    exact hxdiv
