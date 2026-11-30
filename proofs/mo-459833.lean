import OMAStatements.S_mo_459833
import Mathlib

/-!
# Proof of mo-459833: Repeated values of a monomial

Source: https://mathoverflow.net/questions/459833 (asked by Sudharsan Rajendiran)
Proof of `OMA.S_mo_459833.main` from statement PR #92287.

Proof outline (Bombieri-Pila determinant method with generalized Descartes rule of signs):
1. Fix `D = ceil(4 / (3 * ε)) + 1` and consider the `K = (D + 1)(D + 2)/2` monomials `h^a m^b`
   with `a + b ≤ D`. Let `F = D(D + 1)(D + 2)/6` and `E = K(K - 1)/2`, so `F / E ≤ ε`.
2. On any `K` strictly increasing integer solutions `(h_i, m_i)` to `m h^α = m₀ h₀^α`,
   the `K × K` integer matrix `(h_i^a m_i^b)` has nonzero determinant: otherwise a nontrivial
   linear combination of `x^{a - α b}` would have `K` positive roots, contradicting an inductive
   Rolle theorem argument (`exp_poly_roots_eq_zero`) since `Irrational α` makes all exponents
   `a - α b` distinct.
3. On any subinterval of `[H, 2H]` of length `L ≤ H`, expanding each `g_j(x) = κ^b x^{a - α b}`
   to order `K - 1` via `taylor_mean_remainder_bound` and using multilinearity of `Matrix.det`
   bounds `|det|` by `C_raw * (H * M)^F * (L / H)^E`, forcing a contradiction whenever
   `L = H * (C_raw + 1)^{-1/E} * (H * M)^{-F/E}`.
4. Covering `[H, 2H]` by `floor(H / L) + 1` intervals of length `L` and noting each `h` uniquely
   determines `m` yields `count α H M h₀ m₀ ≤ (K - 1) * ((C_raw + 1)^{1/E} + 1) * (H * M)^ε`.
-/

namespace OMA.P_mo_459833

open Set Finset

/-- Monomial exponent pairs `(a, b)` with `a + b ≤ D`. -/
def indexSet (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))).filter (fun p => p.1 + p.2 ≤ D)

lemma mem_indexSet {D : ℕ} {p : ℕ × ℕ} :
    p ∈ indexSet D ↔ p.1 + p.2 ≤ D := by
  simp only [indexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

def diagEmb (D : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun a => (a, D + 1 - a), fun _ _ h => congrArg Prod.fst h⟩

lemma diagEmb_apply (D a : ℕ) : diagEmb D a = (a, D + 1 - a) := rfl

lemma indexSet_succ (D : ℕ) :
    indexSet (D + 1) = indexSet D ∪ (Finset.range (D + 2)).map (diagEmb D) := by
  ext ⟨a, b⟩
  simp only [mem_indexSet, Finset.mem_union, Finset.mem_map, Finset.mem_range, diagEmb_apply]
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · left; omega
    · right; exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
  · rintro (h | ⟨k, hk, hpair⟩)
    · omega
    · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
      omega

lemma indexSet_disjoint (D : ℕ) :
    Disjoint (indexSet D) ((Finset.range (D + 2)).map (diagEmb D)) := by
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ h1 h2
  rw [mem_indexSet] at h1
  simp only [Finset.mem_map, Finset.mem_range, diagEmb_apply] at h2
  rcases h2 with ⟨k, hk, hpair⟩
  rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
  omega

lemma two_mul_sum_range (n : ℕ) : 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp; ring

lemma two_mul_card_indexSet (D : ℕ) : 2 * (indexSet D).card = (D + 1) * (D + 2) := by
  induction D with
  | zero =>
    have h0 : indexSet 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp [mem_indexSet]
    rw [h0]
    norm_num
  | succ D ih =>
    rw [indexSet_succ, Finset.card_union_of_disjoint (indexSet_disjoint D),
      Finset.card_map, Finset.card_range, mul_add, ih]
    ring

lemma card_indexSet_ge_three {D : ℕ} (hD : 1 ≤ D) : 3 ≤ (indexSet D).card := by
  have h := two_mul_card_indexSet D
  have h1 : 6 ≤ (D + 1) * (D + 2) := by nlinarith
  omega

lemma six_mul_sum_fst_indexSet (D : ℕ) :
    6 * ∑ p ∈ indexSet D, p.1 = D * (D + 1) * (D + 2) := by
  induction D with
  | zero =>
    have h0 : indexSet 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp [mem_indexSet]
    rw [h0]
    norm_num
  | succ D ih =>
    rw [indexSet_succ, Finset.sum_union (indexSet_disjoint D), Finset.sum_map]
    have hdiag : ∑ x ∈ Finset.range (D + 2), (diagEmb D x).1 = ∑ x ∈ Finset.range (D + 2), x :=
      Finset.sum_congr rfl fun x _ => rfl
    rw [hdiag, mul_add, ih]
    have hs := two_mul_sum_range (D + 2)
    have h3 : 6 * ∑ k ∈ Finset.range (D + 2), k = 3 * (2 * ∑ k ∈ Finset.range (D + 2), k) := by ring
    rw [h3, hs]
    have hsub : D + 2 - 1 = D + 1 := by omega
    rw [hsub]
    ring

lemma sum_snd_eq_sum_fst_indexSet (D : ℕ) :
    ∑ p ∈ indexSet D, p.2 = ∑ p ∈ indexSet D, p.1 := by
  refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_indexSet] at hp ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]
    omega
  · intro p₁ _ p₂ _ h
    exact Prod.swap_inj.mp h
  · intro q hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    rw [mem_indexSet] at hq ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]
    omega
  · intro p _
    rfl

lemma four_mul_E_eq (D : ℕ) :
    let K := (indexSet D).card
    let F := ∑ p ∈ indexSet D, p.1
    let E := ∑ k ∈ Finset.range K, k
    4 * E = 3 * (D + 3) * F := by
  intro K F E
  have hK : 2 * K = (D + 1) * (D + 2) := two_mul_card_indexSet D
  have hF : 6 * F = D * (D + 1) * (D + 2) := six_mul_sum_fst_indexSet D
  have hE : 2 * E = K * (K - 1) := two_mul_sum_range K
  have hK1 : 1 ≤ K := by
    have : 2 ≤ 2 * K := by rw [hK]; nlinarith
    omega
  have h8E : 8 * E = 2 * K * (2 * K - 2) := by
    have h2K2 : 2 ≤ 2 * K := by omega
    zify [hK1, h2K2] at hE ⊢
    calc
      (8 : ℤ) * (E : ℤ) = 4 * (2 * (E : ℤ)) := by ring
      _ = 4 * ((K : ℤ) * ((K : ℤ) - 1)) := by rw [hE]
      _ = 2 * (K : ℤ) * (2 * (K : ℤ) - 2) := by ring
  have h8E' : 8 * E = (D + 1) * (D + 2) * ((D + 1) * (D + 2) - 2) := by
    rw [h8E, hK]
  have hdiff : (D + 1) * (D + 2) - 2 = D * (D + 3) := by
    have hge : 2 ≤ (D + 1) * (D + 2) := by nlinarith
    zify [hge]
    ring
  rw [hdiff] at h8E'
  have h1 : 8 * E = D * (D + 1) * (D + 2) * (D + 3) := by
    rw [h8E']
    ring
  have h2 : 8 * E = (6 * F) * (D + 3) := by
    rw [h1, hF]
  have h3 : 2 * (4 * E) = 2 * (3 * (D + 3) * F) := by
    calc
      2 * (4 * E) = 8 * E := by ring
      _ = (6 * F) * (D + 3) := h2
      _ = 2 * (3 * (D + 3) * F) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h3

/-- Generalized Descartes' rule of signs on `(0, ∞)` via Rolle's theorem. -/
lemma exp_poly_roots_eq_zero :
    ∀ (n : ℕ) (μ γ x : Fin n → ℝ),
      Function.Injective μ → StrictMono x → (∀ i, 0 < x i) →
      (∀ i, ∑ j, γ j * (x i) ^ (μ j) = 0) → γ = 0 := by
  intro n
  induction n with
  | zero =>
    intro μ γ x _ _ _ _
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro μ γ x hμ hx hxpos hsum
    let G : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), γ j * t ^ (μ j - μ 0)
    have hG_zero : ∀ i : Fin (n + 1), G (x i) = 0 := by
      intro i
      dsimp only [G]
      have hx0 : 0 ≤ x i := le_of_lt (hxpos i)
      calc
        ∑ j : Fin (n + 1), γ j * (x i) ^ (μ j - μ 0)
            = ∑ j : Fin (n + 1), γ j * ((x i) ^ (μ j) * (x i) ^ (-μ 0)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [sub_eq_add_neg, Real.rpow_add (hxpos i)]
        _ = (∑ j : Fin (n + 1), γ j * (x i) ^ (μ j)) * (x i) ^ (-μ 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hsum i, zero_mul]
    have hG_deriv : ∀ t > 0,
        HasDerivAt G (∑ j : Fin (n + 1), γ j * (μ j - μ 0) * t ^ (μ j - μ 0 - 1)) t := by
      intro t ht
      have hterm : ∀ j : Fin (n + 1),
          HasDerivAt (fun s : ℝ => γ j * s ^ (μ j - μ 0))
            (γ j * (μ j - μ 0) * t ^ (μ j - μ 0 - 1)) t := by
        intro j
        have hd := Real.hasDerivAt_rpow_const (p := μ j - μ 0) (Or.inl (ne_of_gt ht))
        simpa [mul_assoc] using hd.const_mul (γ j)
      simpa [G] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
    have hroots : ∀ i : Fin n, ∃ ξ ∈ Set.Ioo (x i.castSucc) (x i.succ),
        ∑ j : Fin (n + 1), γ j * (μ j - μ 0) * ξ ^ (μ j - μ 0 - 1) = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hx (Fin.castSucc_lt_succ (i := i))
      have hcont : ContinuousOn G (Set.Icc (x i.castSucc) (x i.succ)) := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le (hxpos i.castSucc) ht.1
        exact (hG_deriv t htpos).continuousAt.continuousWithinAt
      have heq : G (x i.castSucc) = G (x i.succ) := by
        rw [hG_zero, hG_zero]
      exact exists_hasDerivAt_eq_zero hlt hcont heq fun t ht =>
        hG_deriv t (lt_trans (hxpos i.castSucc) ht.1)
    choose ξ hξ_mem hξ_zero using hroots
    have hξ_mono : StrictMono ξ := by
      intro i₁ i₂ hi
      have hle : i₁.succ ≤ i₂.castSucc := by
        change (i₁ : ℕ) + 1 ≤ (i₂ : ℕ)
        exact hi
      exact lt_of_lt_of_le (hξ_mem i₁).2 (le_trans (hx.monotone hle) (le_of_lt (hξ_mem i₂).1))
    have hξ_pos : ∀ i, 0 < ξ i := fun i => lt_trans (hxpos i.castSucc) (hξ_mem i).1
    let μ' : Fin n → ℝ := fun k => μ k.succ - μ 0 - 1
    let γ' : Fin n → ℝ := fun k => γ k.succ * (μ k.succ - μ 0)
    have hμ'_inj : Function.Injective μ' := by
      intro k₁ k₂ hk
      dsimp only [μ'] at hk
      have h1 : μ k₁.succ = μ k₂.succ := by linarith
      exact Fin.succ_inj.mp (hμ h1)
    have hsum' : ∀ i : Fin n, ∑ k : Fin n, γ' k * (ξ i) ^ (μ' k) = 0 := by
      intro i
      have hz := hξ_zero i
      rw [Fin.sum_univ_succ] at hz
      simpa [γ', μ', sub_self, mul_assoc] using hz
    have hγ'_zero : γ' = 0 := ih μ' γ' ξ hμ'_inj hξ_mono hξ_pos hsum'
    have hγ_succ : ∀ k : Fin n, γ k.succ = 0 := by
      intro k
      have hk := congrFun hγ'_zero k
      dsimp only [γ'] at hk
      rcases mul_eq_zero.mp hk with h0 | hdiff
      · exact h0
      · exfalso
        have : μ k.succ = μ 0 := sub_eq_zero.mp hdiff
        exact Fin.succ_ne_zero k (hμ this)
    have hγ_0 : γ 0 = 0 := by
      have hz := hsum 0
      rw [Fin.sum_univ_succ] at hz
      have hrest : ∑ k : Fin n, γ k.succ * (x 0) ^ (μ k.succ) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hγ_succ k, zero_mul]
      rw [hrest, add_zero] at hz
      rcases mul_eq_zero.mp hz with h0 | hpow
      · exact h0
      · exact absurd hpow (ne_of_gt (Real.rpow_pos_of_pos (hxpos 0) _))
    funext j
    refine Fin.cases hγ_0 hγ_succ j

/-- Non-vanishing of the integer monomial determinant on `K` distinct solutions. -/
lemma det_ne_zero {α : ℝ} (hα_irr : Irrational α) {K : ℕ}
    (a b : Fin K → ℕ) (hab_inj : Function.Injective (fun j => (a j, b j)))
    {h₀ m₀ : ℤ} (hh₀ : 1 ≤ h₀) (hm₀ : 1 ≤ m₀)
    (h m : Fin K → ℤ) (hh_mono : StrictMono h) (hh_pos : ∀ i, 1 ≤ h i)
    (heq : ∀ i, (m i : ℝ) * (h i : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α) :
    (Matrix.of (fun i j : Fin K => (h i) ^ (a j) * (m i) ^ (b j))).det ≠ 0 := by
  intro hdet
  set A_int : Matrix (Fin K) (Fin K) ℤ := Matrix.of (fun i j => (h i) ^ (a j) * (m i) ^ (b j))
  let A : Matrix (Fin K) (Fin K) ℝ := A_int.map (Int.castRingHom ℝ)
  have hAdet : A.det = 0 := by
    dsimp only [A]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAdet
  let κ : ℝ := (m₀ : ℝ) * (h₀ : ℝ) ^ α
  have hh₀_pos : (0 : ℝ) < (h₀ : ℝ) := by exact_mod_cast (by omega : 0 < h₀)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
  have hκ_pos : 0 < κ := mul_pos hm₀_pos (Real.rpow_pos_of_pos hh₀_pos α)
  have hh_rpos : ∀ i, (0 : ℝ) < (h i : ℝ) := fun i => by
    have : 1 ≤ h i := hh_pos i
    exact_mod_cast (by omega : 0 < h i)
  have hm_eq : ∀ i, (m i : ℝ) = κ * (h i : ℝ) ^ (-α) := by
    intro i
    have h1 : (m i : ℝ) * (h i : ℝ) ^ α = κ := heq i
    have hpow_ne : (h i : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hh_rpos i) α)
    calc
      (m i : ℝ) = ((m i : ℝ) * (h i : ℝ) ^ α) * ((h i : ℝ) ^ α)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
      _ = κ * (h i : ℝ) ^ (-α) := by
        rw [h1, Real.rpow_neg (le_of_lt (hh_rpos i))]
  let μ : Fin K → ℝ := fun j => (a j : ℝ) - α * (b j : ℝ)
  let γ : Fin K → ℝ := fun j => v j * κ ^ (b j)
  have hμ_inj : Function.Injective μ := by
    intro j₁ j₂ hμeq
    dsimp only [μ] at hμeq
    by_cases hb : b j₁ = b j₂
    · have ha_real : (a j₁ : ℝ) = (a j₂ : ℝ) := by rw [hb] at hμeq; linarith
      have ha : a j₁ = a j₂ := Nat.cast_injective ha_real
      exact hab_inj (Prod.ext ha hb)
    · exfalso
      have hneZ : ((b j₁ : ℤ) - (b j₂ : ℤ)) ≠ 0 := by omega
      have hden : ((b j₁ : ℝ) - (b j₂ : ℝ)) ≠ 0 := by exact_mod_cast hneZ
      have hα_rat : α = (((a j₁ : ℤ) - (a j₂ : ℤ) : ℚ) : ℝ) /
          (((b j₁ : ℤ) - (b j₂ : ℤ) : ℚ) : ℝ) := by
        push_cast
        have hlin : ((a j₁ : ℝ) - (a j₂ : ℝ)) = α * ((b j₁ : ℝ) - (b j₂ : ℝ)) := by linarith
        exact (eq_div_iff hden).mpr hlin.symm
      rw [← Rat.cast_div] at hα_rat
      exact hα_irr ⟨_, hα_rat.symm⟩
  have hsum : ∀ i : Fin K, ∑ j : Fin K, γ j * (h i : ℝ) ^ (μ j) = 0 := by
    intro i
    have hrow := congrFun hv_mul i
    dsimp only [Matrix.mulVec, dotProduct, A, A_int] at hrow
    simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_mul, Int.cast_pow] at hrow
    calc
      ∑ j : Fin K, γ j * (h i : ℝ) ^ (μ j)
          = ∑ j : Fin K, ((h i : ℝ) ^ (a j) * (m i : ℝ) ^ (b j)) * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hm_eq i, mul_pow, ← Real.rpow_natCast ((h i : ℝ) ^ (-α)) (b j),
              ← Real.rpow_mul (le_of_lt (hh_rpos i)),
              ← Real.rpow_natCast (h i : ℝ) (a j),
              mul_comm (κ ^ (b j)), ← mul_assoc, ← Real.rpow_add (hh_rpos i)]
            have hexp : (a j : ℝ) + (-α) * (b j : ℝ) = μ j := by
              dsimp only [μ]; ring
            rw [hexp]
            dsimp only [γ]
            ring
      _ = 0 := hrow
  have hγ_zero : γ = 0 := exp_poly_roots_eq_zero K μ γ (fun i => (h i : ℝ))
    hμ_inj (fun i₁ i₂ hlt => Int.cast_lt.mpr (hh_mono hlt)) hh_rpos hsum
  apply hv_ne
  funext j
  have hj := congrFun hγ_zero j
  dsimp only [γ] at hj
  exact (mul_eq_zero.mp hj).resolve_right (pow_ne_zero _ (ne_of_gt hκ_pos))

/-- Iterated derivative of `y ↦ y ^ μ`. -/
lemma iteratedDeriv_rpow_const_eq :
    ∀ (k : ℕ) (μ x : ℝ),
      iteratedDeriv k (fun y : ℝ => y ^ μ) x =
        (∏ i ∈ Finset.range k, (μ - i)) * x ^ (μ - k) := by
  intro k
  induction k with
  | zero =>
    intro μ x
    simp
  | succ k ih =>
    intro μ x
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun y : ℝ => y ^ μ) = fun y : ℝ => μ * y ^ (μ - 1) := by
      funext y
      exact Real.deriv_rpow_const y μ
    rw [hfun, iteratedDeriv_const_mul_field, ih (μ - 1) x]
    have hprod : ∏ i ∈ Finset.range (k + 1), (μ - (i : ℝ)) =
        μ * ∏ i ∈ Finset.range k, ((μ - 1) - (i : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    have hexp : μ - 1 - (k : ℝ) = μ - ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hprod, hexp, mul_assoc]

/-- Finset index sum lower bound for maps injective below `K`. -/
lemma sum_range_le_sum_of_injOn {K : ℕ} (σ : Fin K → Fin (K + 1))
    (hinj : Set.InjOn σ {j : Fin K | (σ j : ℕ) < K}) :
    ∑ k ∈ Finset.range K, k ≤ ∑ j : Fin K, (σ j : ℕ) := by
  let S : Finset (Fin K) := Finset.univ.filter (fun j => (σ j : ℕ) < K)
  let T : Finset ℕ := S.image (fun j => (σ j : ℕ))
  have hT_sub : T ⊆ Finset.range K := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr hj.2
  have hS_sum : ∑ j ∈ S, (σ j : ℕ) = ∑ t ∈ T, t := by
    symm
    refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ h => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    exact hinj hj₁.2 hj₂.2 (Fin.ext h)
  have hT_card : T.card = S.card := by
    refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ h => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    exact hinj hj₁.2 hj₂.2 (Fin.ext h)
  have hSc_card : (Finset.range K \ T).card = Sᶜ.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Finset.card_range, hT_card,
      Finset.card_compl, Fintype.card_fin]
  have hdiff_le : ∑ u ∈ Finset.range K \ T, u ≤ ∑ j ∈ Sᶜ, (σ j : ℕ) := by
    calc
      ∑ u ∈ Finset.range K \ T, u ≤ ∑ _u ∈ Finset.range K \ T, K := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hlt := Finset.mem_range.mp (Finset.sdiff_subset hu)
        omega
      _ = (Finset.range K \ T).card * K := by simp
      _ = Sᶜ.card * K := by rw [hSc_card]
      _ = ∑ j ∈ Sᶜ, (σ j : ℕ) := by
        symm
        calc
          ∑ j ∈ Sᶜ, (σ j : ℕ) = ∑ _j ∈ Sᶜ, K := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hnot : ¬ (σ j : ℕ) < K := by
              intro hlt
              exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            have hle : (σ j : ℕ) ≤ K := Nat.lt_succ_iff.mp (σ j).isLt
            omega
          _ = Sᶜ.card * K := by simp
  have hrange_split : ∑ k ∈ Finset.range K, k = (∑ t ∈ T, t) + ∑ u ∈ Finset.range K \ T, u := by
    rw [← Finset.sum_sdiff hT_sub, add_comm]
  have huniv_split : ∑ j : Fin K, (σ j : ℕ) = (∑ j ∈ S, (σ j : ℕ)) + ∑ j ∈ Sᶜ, (σ j : ℕ) := by
    rw [← Finset.sum_add_sum_compl S (fun j => (σ j : ℕ))]
  omega

/-- Upper bound on the absolute value of the determinant for `K` closely spaced solutions. -/
lemma abs_det_le {α : ℝ} (hα : 0 < α) {D K : ℕ} (hD : 1 ≤ D) (hK : K = (indexSet D).card)
    (a b : Fin K → ℕ) (ha_le : ∀ j, a j ≤ D) (hb_le : ∀ j, b j ≤ D)
    (ha_sum : ∑ j, a j = ∑ p ∈ indexSet D, p.1)
    (hb_sum : ∑ j, b j = ∑ p ∈ indexSet D, p.1)
    {H M : ℝ} (hH : 1 ≤ H) (hM : 1 ≤ M)
    {h₀ m₀ : ℤ} (h_h₀_lo : H ≤ h₀) (h_h₀_hi : (h₀ : ℝ) ≤ 2 * H)
    (h_m₀_lo : M ≤ m₀) (h_m₀_hi : (m₀ : ℝ) ≤ 2 * M)
    (h m : Fin K → ℤ) (hh_mono : StrictMono h)
    (hh_lo : ∀ i, H ≤ (h i : ℝ)) (hh_hi : ∀ i, (h i : ℝ) ≤ 2 * H)
    (heq : ∀ i, (m i : ℝ) * (h i : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α)
    {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ H)
    (hspan : ∀ i, (h i : ℝ) - (h ⟨0, by rw [hK]; have := card_indexSet_ge_three hD; omega⟩ : ℝ) ≤ L) :
    let F := ∑ p ∈ indexSet D, p.1
    let E := ∑ k ∈ Finset.range K, k
    let B₀ : ℝ := (D + α * D + K + 1) ^ K * (2 : ℝ) ^ D * (2 : ℝ) ^ ((α + 1) * D)
    |((Matrix.of (fun i j : Fin K => (h i) ^ (a j) * (m i) ^ (b j))).det : ℝ)| ≤
      (K + 1 : ℝ) ^ K * (Nat.factorial K : ℝ) * B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E := by
  intro F E B₀
  have hK3 : 3 ≤ K := by rw [hK]; exact card_indexSet_ge_three hD
  have : NeZero K := ⟨by omega⟩
  let K₀ : ℕ := K - 1
  have hK_succ : K₀ + 1 = K := by omega
  let i₀ : Fin K := ⟨0, by omega⟩
  let x₀ : ℝ := (h i₀ : ℝ)
  have hx₀_ge_H : H ≤ x₀ := hh_lo i₀
  have hx₀_lt_2H : x₀ < 2 * H := by
    let i₁ : Fin K := ⟨1, by omega⟩
    have hlt : h i₀ < h i₁ := hh_mono (Fin.mk_lt_mk.mpr (by omega))
    have hltR : x₀ < (h i₁ : ℝ) := Int.cast_lt.mpr hlt
    exact lt_of_lt_of_le hltR (hh_hi i₁)
  let κ : ℝ := (m₀ : ℝ) * (h₀ : ℝ) ^ α
  have hh₀_pos : (0 : ℝ) < h₀ := lt_of_lt_of_le (by linarith) h_h₀_lo
  have hm₀_pos : (0 : ℝ) < m₀ := lt_of_lt_of_le (by linarith) h_m₀_lo
  have hκ_pos : 0 < κ := mul_pos hm₀_pos (Real.rpow_pos_of_pos hh₀_pos α)
  let g : Fin K → ℝ → ℝ := fun j x => κ ^ (b j) * x ^ ((a j : ℝ) - α * (b j : ℝ))
  have hB₀_pos : 0 < B₀ := by positivity
  have hderiv_bound : ∀ j : Fin K, ∀ k ≤ K, ∀ x ∈ Set.Icc H (2 * H),
      |iteratedDeriv k (g j) x| ≤ B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ k := by
    intro j k hk x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    have hiter : iteratedDeriv k (g j) x =
        κ ^ (b j) * (∏ r ∈ Finset.range k, ((a j : ℝ) - α * (b j : ℝ) - r)) *
          x ^ ((a j : ℝ) - α * (b j : ℝ) - k) := by
      dsimp only [g]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_const_eq]
      ring
    rw [hiter]
    have hsplit : x ^ ((a j : ℝ) - α * (b j : ℝ) - k) =
        x ^ (a j) * x ^ (-α * (b j : ℝ)) * x ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast x (a j), ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      congr 1; ring
    have hprod_bound : |∏ r ∈ Finset.range k, ((a j : ℝ) - α * (b j : ℝ) - r)| ≤
        (D + α * D + K + 1) ^ K := by
      rw [Finset.abs_prod]
      have hterm : ∀ r ∈ Finset.range k,
          |(a j : ℝ) - α * (b j : ℝ) - r| ≤ D + α * D + K + 1 := by
        intro r hr
        have hrK : (r : ℝ) ≤ K := by exact_mod_cast (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hr) hk))
        have haR : (a j : ℝ) ≤ D := by exact_mod_cast ha_le j
        have hbR : (b j : ℝ) ≤ D := by exact_mod_cast hb_le j
        calc
          |(a j : ℝ) - α * (b j : ℝ) - r|
              ≤ |(a j : ℝ)| + |α * (b j : ℝ)| + |(r : ℝ)| := by
                have habs1 : |(a j : ℝ) - α * (b j : ℝ) - r| ≤
                    |(a j : ℝ) - α * (b j : ℝ)| + |(r : ℝ)| := by
                  rw [sub_eq_add_neg]
                  simpa [abs_neg] using abs_add_le ((a j : ℝ) - α * (b j : ℝ)) (-(r : ℝ))
                have habs2 : |(a j : ℝ) - α * (b j : ℝ)| ≤ |(a j : ℝ)| + |α * (b j : ℝ)| := by
                  rw [sub_eq_add_neg]
                  simpa [abs_neg] using abs_add_le (a j : ℝ) (-(α * (b j : ℝ)))
                linarith [habs1, habs2]
          _ = (a j : ℝ) + α * (b j : ℝ) + (r : ℝ) := by
                rw [abs_of_nonneg (Nat.cast_nonneg _),
                  abs_of_nonneg (mul_nonneg (le_of_lt hα) (Nat.cast_nonneg _)),
                  abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ D + α * D + K + 1 := by nlinarith
      calc
        ∏ r ∈ Finset.range k, |(a j : ℝ) - α * (b j : ℝ) - r|
            ≤ ∏ _r ∈ Finset.range k, (D + α * D + K + 1) :=
              Finset.prod_le_prod (fun r _ => abs_nonneg _) hterm
        _ = (D + α * D + K + 1) ^ k := by simp
        _ ≤ (D + α * D + K + 1) ^ K := by
              have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
              have h2 : 0 ≤ α * (D : ℝ) := mul_nonneg (le_of_lt hα) (Nat.cast_nonneg _)
              have h3 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
              exact pow_le_pow_right₀ (by linarith) hk
    have hxa : x ^ (a j) ≤ (2 : ℝ) ^ D * H ^ (a j) := by
      have h2a : (2 : ℝ) ^ (a j) ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) (ha_le j)
      calc
        x ^ (a j) ≤ (2 * H) ^ (a j) := pow_le_pow_left₀ (le_of_lt hxpos) hx.2 (a j)
        _ = (2 : ℝ) ^ (a j) * H ^ (a j) := mul_pow 2 H (a j)
        _ ≤ (2 : ℝ) ^ D * H ^ (a j) := by gcongr
    have hκx : κ * x ^ (-α) ≤ (2 : ℝ) ^ (α + 1) * M := by
      have hdiv : (h₀ : ℝ) / x ≤ 2 := by
        rw [div_le_iff₀ hxpos]
        linarith [hx.1]
      have hpow_div : ((h₀ : ℝ) / x) ^ α ≤ (2 : ℝ) ^ α :=
        Real.rpow_le_rpow (div_nonneg (le_of_lt hh₀_pos) (le_of_lt hxpos)) hdiv (le_of_lt hα)
      calc
        κ * x ^ (-α) = (m₀ : ℝ) * ((h₀ : ℝ) ^ α * x ^ (-α)) := by dsimp only [κ]; ring
        _ = (m₀ : ℝ) * ((h₀ : ℝ) / x) ^ α := by
          rw [Real.rpow_neg (le_of_lt hxpos), ← Real.inv_rpow (le_of_lt hxpos),
            ← Real.mul_rpow (le_of_lt hh₀_pos) (inv_nonneg.mpr (le_of_lt hxpos)),
            div_eq_mul_inv]
        _ ≤ (2 * M) * (2 : ℝ) ^ α := by gcongr
        _ = (2 : ℝ) ^ (α + 1) * M := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
    have hκxb : κ ^ (b j) * x ^ (-α * (b j : ℝ)) ≤ (2 : ℝ) ^ ((α + 1) * D) * M ^ (b j) := by
      have hκx_pos : 0 ≤ κ * x ^ (-α) :=
        mul_nonneg (le_of_lt hκ_pos) (Real.rpow_nonneg (le_of_lt hxpos) (-α))
      have h2b : (2 : ℝ) ^ ((α + 1) * (b j : ℝ)) ≤ (2 : ℝ) ^ ((α + 1) * D) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (b j : ℝ) ≤ D := by exact_mod_cast hb_le j
          nlinarith)
      calc
        κ ^ (b j) * x ^ (-α * (b j : ℝ))
            = (κ * x ^ (-α)) ^ (b j) := by
              rw [mul_pow κ (x ^ (-α)) (b j), ← Real.rpow_natCast (x ^ (-α)) (b j),
                Real.rpow_mul (le_of_lt hxpos)]
        _ ≤ ((2 : ℝ) ^ (α + 1) * M) ^ (b j) := pow_le_pow_left₀ hκx_pos hκx (b j)
        _ = ((2 : ℝ) ^ (α + 1)) ^ (b j) * M ^ (b j) := mul_pow _ M (b j)
        _ = (2 : ℝ) ^ ((α + 1) * (b j : ℝ)) * M ^ (b j) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (α + 1)) (b j),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (2 : ℝ) ^ ((α + 1) * D) * M ^ (b j) := by gcongr
    have hxk : x ^ (-(k : ℝ)) ≤ (H⁻¹) ^ k := by
      rw [Real.rpow_neg (le_of_lt hxpos), Real.rpow_natCast, inv_pow]
      exact inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hx.1 k)
    have hval_pos : 0 ≤ κ ^ (b j) * x ^ ((a j : ℝ) - α * (b j : ℝ) - k) :=
      mul_nonneg (pow_nonneg (le_of_lt hκ_pos) _) (Real.rpow_nonneg (le_of_lt hxpos) _)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hκ_pos) _),
      abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _)]
    calc
      κ ^ (b j) * |∏ r ∈ Finset.range k, ((a j : ℝ) - α * (b j : ℝ) - r)| *
          x ^ ((a j : ℝ) - α * (b j : ℝ) - k)
          = |∏ r ∈ Finset.range k, ((a j : ℝ) - α * (b j : ℝ) - r)| *
              (x ^ (a j) * (κ ^ (b j) * x ^ (-α * (b j : ℝ))) * x ^ (-(k : ℝ))) := by
            rw [hsplit]; ring
      _ ≤ (D + α * D + K + 1) ^ K *
            (((2 : ℝ) ^ D * H ^ (a j)) * ((2 : ℝ) ^ ((α + 1) * D) * M ^ (b j)) * (H⁻¹) ^ k) := by
            gcongr
      _ = B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ k := by
            dsimp only [B₀]; ring
  have hContDiff : ∀ j : Fin K, ContDiffOn ℝ K (g j) (Set.Icc x₀ (2 * H)) := by
    intro j x hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith) hx.1)
    exact (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (p := (a j : ℝ) - α * (b j : ℝ))
        (n := (K : ℕ∞)) hxne)).contDiffWithinAt
  have hUnique : UniqueDiffOn ℝ (Set.Icc x₀ (2 * H)) := uniqueDiffOn_Icc hx₀_lt_2H
  have hwithin : ∀ j : Fin K, ∀ k ≤ K, ∀ y ∈ Set.Icc x₀ (2 * H),
      iteratedDerivWithin k (g j) (Set.Icc x₀ (2 * H)) y = iteratedDeriv k (g j) y := by
    intro j k hk y hy
    have hyne : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith) hy.1)
    have hcd : ContDiffAt ℝ k (g j) y :=
      contDiffAt_const.mul
        (Real.contDiffAt_rpow_const_of_ne (p := (a j : ℝ) - α * (b j : ℝ))
          (n := (k : ℕ∞)) hyne)
    exact iteratedDerivWithin_eq_iteratedDeriv hUnique hcd hy
  let t : Fin K → ℝ := fun i => (h i : ℝ) - x₀
  have ht_nonneg : ∀ i, 0 ≤ t i := fun i =>
    sub_nonneg.mpr (Int.cast_le.mpr (hh_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
  have ht_le : ∀ i, t i ≤ L := hspan
  let c : Fin K → Fin K → ℝ := fun j k =>
    (Nat.factorial (k : ℕ) : ℝ)⁻¹ * iteratedDerivWithin (k : ℕ) (g j) (Set.Icc x₀ (2 * H)) x₀
  let R : Fin K → Fin K → ℝ := fun j i =>
    g j (h i : ℝ) - taylorWithinEval (g j) K₀ (Set.Icc x₀ (2 * H)) x₀ (h i : ℝ)
  let W : Fin K → Fin (K + 1) → Fin K → ℝ := fun j =>
    Fin.snoc (fun k : Fin K => fun i => c j k * (t i) ^ (k : ℕ)) (fun i => R j i)
  have hW_castSucc : ∀ j (k : Fin K) i, W j k.castSucc i = c j k * (t i) ^ (k : ℕ) := by
    intro j k i; simp [W]
  have hW_last : ∀ j i, W j (Fin.last K) i = R j i := by
    intro j i; simp [W]
  have hA_eq : ∀ j i : Fin K,
      ((h i : ℝ) ^ (a j) * (m i : ℝ) ^ (b j)) = ∑ k : Fin (K + 1), W j k i := by
    intro j i
    have hi_pos : (0 : ℝ) < h i := lt_of_lt_of_le (by linarith) (hh_lo i)
    have hm_eq_i : (m i : ℝ) = κ * (h i : ℝ) ^ (-α) := by
      have hpow_ne : (h i : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hi_pos α)
      calc
        (m i : ℝ) = ((m i : ℝ) * (h i : ℝ) ^ α) * ((h i : ℝ) ^ α)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
        _ = κ * (h i : ℝ) ^ (-α) := by
          rw [heq i, Real.rpow_neg (le_of_lt hi_pos)]
    have hg_eq : (h i : ℝ) ^ (a j) * (m i : ℝ) ^ (b j) = g j (h i : ℝ) := by
      dsimp only [g]
      rw [hm_eq_i, mul_pow, ← Real.rpow_natCast ((h i : ℝ) ^ (-α)) (b j),
        ← Real.rpow_mul (le_of_lt hi_pos),
        ← Real.rpow_natCast (h i : ℝ) (a j),
        mul_left_comm, ← Real.rpow_add hi_pos]
      congr 2
      ring
    rw [hg_eq, Fin.sum_univ_castSucc]
    simp only [hW_castSucc, hW_last, R]
    have htaylor : taylorWithinEval (g j) K₀ (Set.Icc x₀ (2 * H)) x₀ (h i : ℝ) =
        ∑ k : Fin K, c j k * (t i) ^ (k : ℕ) := by
      rw [taylor_within_apply, hK_succ, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c, t]
      rw [smul_eq_mul]
      ring
    linarith [htaylor]
  set A_int : Matrix (Fin K) (Fin K) ℤ := Matrix.of (fun i j => (h i) ^ (a j) * (m i) ^ (b j))
  let A : Matrix (Fin K) (Fin K) ℝ := A_int.map (Int.castRingHom ℝ)
  have hA_det_eq : (A_int.det : ℝ) = ∑ σ : Fin K → Fin (K + 1), Matrix.det (fun j => W j (σ j)) := by
    have h1 : (A_int.det : ℝ) = A.det := by
      dsimp only [A]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have h2 : A.det = A.transpose.det := (Matrix.det_transpose A).symm
    have h3 : A.transpose = fun j => ∑ k : Fin (K + 1), W j k := by
      ext j i
      dsimp only [Matrix.transpose_apply, A, A_int]
      simp only [Matrix.map_apply, Matrix.of_apply, eq_intCast, Int.cast_mul, Int.cast_pow,
        Finset.sum_apply]
      exact hA_eq j i
    rw [h1, h2, h3]
    exact (Matrix.detRowAlternating : (Fin K → ℝ) [⋀^(Fin K)]→ₗ[ℝ] ℝ).toMultilinearMap.map_sum
      (fun j k => W j k)
  have hW_bound : ∀ j (k : Fin (K + 1)) i,
      |W j k i| ≤ B₀ * H ^ (a j) * M ^ (b j) * (L * H⁻¹) ^ (k : ℕ) := by
    intro j k i
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.val_last, hW_last, R]
      have hi_mem : (h i : ℝ) ∈ Set.Icc x₀ (2 * H) :=
        ⟨Int.cast_le.mpr (hh_mono.monotone (Fin.zero_le i)), hh_hi i⟩
      have hcd_succ : ContDiffOn ℝ (K₀ + 1) (g j) (Set.Icc x₀ (2 * H)) := by
        rw [← Nat.cast_one, ← Nat.cast_add, hK_succ]; exact hContDiff j
      have hrem := taylor_mean_remainder_bound (le_of_lt hx₀_lt_2H) hcd_succ hi_mem
        (C := B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ K) fun y hy => by
          rw [hK_succ, hwithin j K le_rfl y hy, Real.norm_eq_abs]
          exact hderiv_bound j K le_rfl y ⟨le_trans hx₀_ge_H hy.1, hy.2⟩
      rw [Real.norm_eq_abs, hK_succ] at hrem
      have hfact : (1 : ℝ) ≤ (Nat.factorial K₀ : ℝ) := by exact_mod_cast Nat.factorial_pos K₀
      have hrem2 : |g j (h i : ℝ) - taylorWithinEval (g j) K₀ (Set.Icc x₀ (2 * H)) x₀ (h i : ℝ)| ≤
          B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ K * (t i) ^ K := by
        calc
          _ ≤ B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ K * (t i) ^ K / (Nat.factorial K₀ : ℝ) := hrem
          _ ≤ B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ K * (t i) ^ K / 1 := by
            gcongr
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hB₀_pos)
              (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _))
              (pow_nonneg (inv_nonneg.mpr (by linarith)) _))
              (pow_nonneg (ht_nonneg i) _)
          _ = _ := div_one _
      calc
        _ ≤ B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ K * (t i) ^ K := hrem2
        _ ≤ B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ K * L ^ K := by
          gcongr
          · exact ht_nonneg i
          · exact ht_le i
        _ = B₀ * H ^ (a j) * M ^ (b j) * (L * H⁻¹) ^ K := by
          rw [mul_pow]; ring
    · intro k₀
      simp only [Fin.val_castSucc, hW_castSucc]
      have hx₀_mem : x₀ ∈ Set.Icc x₀ (2 * H) := ⟨le_rfl, le_of_lt hx₀_lt_2H⟩
      have hx₀_mem' : x₀ ∈ Set.Icc H (2 * H) := ⟨hx₀_ge_H, le_of_lt hx₀_lt_2H⟩
      have hk_le : (k₀ : ℕ) ≤ K := le_of_lt k₀.isLt
      have hc_bound : |c j k₀| ≤ B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ (k₀ : ℕ) := by
        dsimp only [c]
        rw [hwithin j (k₀ : ℕ) hk_le x₀ hx₀_mem, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hfact : (Nat.factorial (k₀ : ℕ) : ℝ)⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]
          right
          exact_mod_cast Nat.factorial_pos (k₀ : ℕ)
        calc
          (Nat.factorial (k₀ : ℕ) : ℝ)⁻¹ * |iteratedDeriv (k₀ : ℕ) (g j) x₀|
              ≤ 1 * (B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ (k₀ : ℕ)) := by
                gcongr
                exact hderiv_bound j (k₀ : ℕ) hk_le x₀ hx₀_mem'
          _ = _ := one_mul _
      have ht_bound : |(t i) ^ (k₀ : ℕ)| ≤ L ^ (k₀ : ℕ) := by
        rw [abs_of_nonneg (pow_nonneg (ht_nonneg i) _)]
        exact pow_le_pow_left₀ (ht_nonneg i) (ht_le i) (k₀ : ℕ)
      calc
        |c j k₀ * (t i) ^ (k₀ : ℕ)| = |c j k₀| * |(t i) ^ (k₀ : ℕ)| := abs_mul _ _
        _ ≤ (B₀ * H ^ (a j) * M ^ (b j) * (H⁻¹) ^ (k₀ : ℕ)) * L ^ (k₀ : ℕ) := by gcongr
        _ = B₀ * H ^ (a j) * M ^ (b j) * (L * H⁻¹) ^ (k₀ : ℕ) := by rw [mul_pow]; ring
  have hterm_bound : ∀ σ : Fin K → Fin (K + 1),
      |Matrix.det (fun j => W j (σ j))| ≤
        (Nat.factorial K : ℝ) * B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E := by
    intro σ
    by_cases hinj : Set.InjOn σ {j : Fin K | (σ j : ℕ) < K}
    · have hsum_exp : E ≤ ∑ j : Fin K, (σ j : ℕ) := by
        simpa [E] using sum_range_le_sum_of_injOn σ hinj
      have hLH_nonneg : 0 ≤ L * H⁻¹ := mul_nonneg (le_of_lt hL_pos) (inv_nonneg.mpr (by linarith))
      have hLH_le_one : L * H⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        exact hL_le
      have hM_det : |Matrix.det (Matrix.of (fun j => W j (σ j)))| ≤
          ∑ τ : Equiv.Perm (Fin K), ∏ j : Fin K, |W (τ j) (σ (τ j)) j| := by
        rw [Matrix.det_apply']
        calc
          |∑ τ : Equiv.Perm (Fin K), (Equiv.Perm.sign τ : ℝ) • ∏ j : Fin K, W (τ j) (σ (τ j)) j|
              ≤ ∑ τ : Equiv.Perm (Fin K), |(Equiv.Perm.sign τ : ℝ) • ∏ j : Fin K, W (τ j) (σ (τ j)) j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ τ : Equiv.Perm (Fin K), ∏ j : Fin K, |W (τ j) (σ (τ j)) j| := by
                refine Finset.sum_congr rfl fun τ _ => ?_
                have hsign : |((Equiv.Perm.sign τ : ℤ) : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
                rw [smul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
      have hperm_bound : ∀ τ : Equiv.Perm (Fin K),
          ∏ j : Fin K, |W (τ j) (σ (τ j)) j| ≤ B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E := by
        intro τ
        calc
          ∏ j : Fin K, |W (τ j) (σ (τ j)) j|
              ≤ ∏ j : Fin K, (B₀ * H ^ (a (τ j)) * M ^ (b (τ j)) * (L * H⁻¹) ^ (σ (τ j) : ℕ)) :=
                Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => hW_bound (τ j) (σ (τ j)) j
          _ = ∏ j : Fin K, (B₀ * H ^ (a j) * M ^ (b j) * (L * H⁻¹) ^ (σ j : ℕ)) :=
                Equiv.prod_comp τ (fun j => B₀ * H ^ (a j) * M ^ (b j) * (L * H⁻¹) ^ (σ j : ℕ))
          _ = (∏ _j : Fin K, B₀) * (∏ j : Fin K, H ^ (a j)) * (∏ j : Fin K, M ^ (b j)) *
                (∏ j : Fin K, (L * H⁻¹) ^ (σ j : ℕ)) := by
                simp only [Finset.prod_mul_distrib]
          _ = B₀ ^ K * H ^ F * M ^ F * (L * H⁻¹) ^ (∑ j : Fin K, (σ j : ℕ)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
                  Finset.prod_pow_eq_pow_sum, ha_sum, hb_sum]
          _ = B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ (∑ j : Fin K, (σ j : ℕ)) := by
                rw [mul_pow]; ring
          _ ≤ B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hLH_nonneg hLH_le_one hsum_exp)
                  (mul_nonneg (pow_nonneg (le_of_lt hB₀_pos) _)
                    (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _))
      calc
        |Matrix.det (fun j => W j (σ j))|
            ≤ ∑ _τ : Equiv.Perm (Fin K), (B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E) :=
              le_trans hM_det (Finset.sum_le_sum fun τ _ => hperm_bound τ)
        _ = (Nat.factorial K : ℝ) * B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
              ring
    · have hex : ∃ j₁ ∈ {j : Fin K | (σ j : ℕ) < K}, ∃ j₂ ∈ {j : Fin K | (σ j : ℕ) < K},
          σ j₁ = σ j₂ ∧ j₁ ≠ j₂ := by
        simpa [Set.InjOn, not_forall, exists_prop, and_assoc] using hinj
      rcases hex with ⟨j₁, hj₁, j₂, hj₂, hσeq, hne⟩
      let k : Fin K := ⟨(σ j₁ : ℕ), hj₁⟩
      have hk1 : σ j₁ = k.castSucc := Fin.ext rfl
      have hk2 : σ j₂ = k.castSucc := hσeq.symm.trans hk1
      let v : Fin K → ℝ := fun i => (t i) ^ (k : ℕ)
      let N : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun j => W j (σ j))
      have hN1 : N j₁ = c j₁ k • v := by
        ext i; simp [N, hk1, hW_castSucc, v, smul_eq_mul]
      have hN2 : N j₂ = c j₂ k • v := by
        ext i; simp [N, hk2, hW_castSucc, v, smul_eq_mul]
      have hdet_zero : N.det = 0 := by
        have hN_eq : N = Matrix.updateRow N j₁ (c j₁ k • v) := by
          ext r i
          by_cases hr : r = j₁
          · subst hr; simp [Matrix.updateRow_apply, hN1]
          · simp [Matrix.updateRow_apply, hr]
        have hN1_eq : Matrix.updateRow N j₁ v =
            Matrix.updateRow (Matrix.updateRow N j₁ v) j₂ (c j₂ k • v) := by
          ext r i
          by_cases hr : r = j₂
          · subst hr; simp [Matrix.updateRow_apply, hne.symm, hN2]
          · simp [Matrix.updateRow_apply, hr]
        have hN2_det : (Matrix.updateRow (Matrix.updateRow N j₁ v) j₂ v).det = 0 :=
          Matrix.det_zero_of_row_eq hne (by simp [hne])
        rw [hN_eq, Matrix.det_updateRow_smul, hN1_eq, Matrix.det_updateRow_smul, hN2_det,
          mul_zero, mul_zero]
      rw [show (fun j => W j (σ j)) = N from rfl, hdet_zero, abs_zero]
      positivity
  rw [hA_det_eq]
  calc
    |∑ σ : Fin K → Fin (K + 1), Matrix.det (fun j => W j (σ j))|
        ≤ ∑ σ : Fin K → Fin (K + 1), |Matrix.det (fun j => W j (σ j))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Fin K → Fin (K + 1), ((Nat.factorial K : ℝ) * B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E) :=
          Finset.sum_le_sum fun σ _ => hterm_bound σ
    _ = (K + 1 : ℝ) ^ K * (Nat.factorial K : ℝ) * B₀ ^ K * (H * M) ^ F * (L * H⁻¹) ^ E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

end OMA.P_mo_459833

theorem OMA.solution : type_of% @OMA.S_mo_459833.main := by
  intro α hα hα_irr ε hε
  let D : ℕ := Nat.ceil (4 / (3 * ε)) + 1
  have hD : 1 ≤ D := Nat.le_add_left 1 _
  let idx := OMA.P_mo_459833.indexSet D
  let K : ℕ := idx.card
  have hK3 : 3 ≤ K := OMA.P_mo_459833.card_indexSet_ge_three hD
  let K₀ : ℕ := K - 1
  have hK_succ : K₀ + 1 = K := by omega
  let F : ℕ := ∑ p ∈ idx, p.1
  let E : ℕ := ∑ k ∈ Finset.range K, k
  have h4E : 4 * E = 3 * (D + 3) * F := OMA.P_mo_459833.four_mul_E_eq D
  have hE_pos : 0 < E := by
    have h2E := OMA.P_mo_459833.two_mul_sum_range K
    have : 6 ≤ K * (K - 1) := by nlinarith
    omega
  have hF_div_E : (F : ℝ) / (E : ℝ) ≤ ε := by
    have hceil : 4 / (3 * ε) ≤ (D : ℝ) := by
      have : 4 / (3 * ε) ≤ (Nat.ceil (4 / (3 * ε)) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (4 / (3 * ε)) : ℝ) ≤ (D : ℝ) := by
        dsimp only [D]; push_cast; linarith
      linarith
    have h4 : (4 : ℝ) ≤ 3 * (D + 3 : ℝ) * ε := by
      have h1 : 4 ≤ (D : ℝ) * (3 * ε) := (div_le_iff₀ (by positivity)).mp hceil
      linarith
    have h4E_R : (4 : ℝ) * (E : ℝ) = 3 * ((D : ℝ) + 3) * (F : ℝ) := by
      exact_mod_cast h4E
    have hFE : (F : ℝ) ≤ ε * (E : ℝ) := by
      have hmul : 3 * ((D : ℝ) + 3) * (F : ℝ) ≤ 3 * ((D : ℝ) + 3) * (ε * (E : ℝ)) := by
        calc
          3 * ((D : ℝ) + 3) * (F : ℝ) = 4 * (E : ℝ) := h4E_R.symm
          _ ≤ (3 * ((D : ℝ) + 3) * ε) * (E : ℝ) := by gcongr
          _ = 3 * ((D : ℝ) + 3) * (ε * (E : ℝ)) := by ring
      have hpos : (0 : ℝ) < 3 * ((D : ℝ) + 3) := by positivity
      exact le_of_mul_le_mul_left hmul hpos
    exact (div_le_iff₀ (by exact_mod_cast hE_pos)).mpr hFE
  let e : Fin K ≃ idx :=
    (Fin.castOrderIso (Fintype.card_coe idx).symm).toEquiv.trans (Fintype.equivFin idx).symm
  let a : Fin K → ℕ := fun j => (e j).1.1
  let b : Fin K → ℕ := fun j => (e j).1.2
  have hab_inj : Function.Injective (fun j => (a j, b j)) := by
    intro j₁ j₂ h
    exact e.injective (Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
  have ha_le : ∀ j, a j ≤ D := fun j => by
    have := (OMA.P_mo_459833.mem_indexSet).mp (e j).2
    dsimp only [a]; omega
  have hb_le : ∀ j, b j ≤ D := fun j => by
    have := (OMA.P_mo_459833.mem_indexSet).mp (e j).2
    dsimp only [b]; omega
  have ha_sum : ∑ j : Fin K, a j = F := by
    simpa [a] using Equiv.sum_comp e (fun p : idx => p.1.1) |>.trans (Finset.sum_attach idx Prod.fst)
  have hb_sum : ∑ j : Fin K, b j = F := by
    calc
      ∑ j : Fin K, b j = ∑ p ∈ idx, p.2 :=
        (Equiv.sum_comp e (fun p : idx => p.1.2)).trans (Finset.sum_attach idx Prod.snd)
      _ = F := OMA.P_mo_459833.sum_snd_eq_sum_fst_indexSet D
  let B₀ : ℝ := (D + α * D + K + 1) ^ K * (2 : ℝ) ^ D * (2 : ℝ) ^ ((α + 1) * D)
  let C_raw : ℝ := (K + 1 : ℝ) ^ K * (Nat.factorial K : ℝ) * B₀ ^ K
  let C₁ : ℝ := C_raw + 1
  have hC_raw_pos : 0 < C_raw := by
    dsimp only [C_raw, B₀]
    have h1 : (0 : ℝ) < D + α * D + K + 1 := by positivity
    have h2 : (0 : ℝ) < Nat.factorial K := by exact_mod_cast Nat.factorial_pos K
    positivity
  have hC₁_gt_one : 1 < C₁ := by dsimp only [C₁]; linarith [hC_raw_pos]
  have hC₁_pos : 0 < C₁ := by linarith
  refine ⟨(K - 1 : ℝ) * (C₁ ^ ((1 : ℝ) / (E : ℝ)) + 1), ?_⟩
  intro H M hH hM h₀ m₀ h_h₀_lo h_h₀_hi h_m₀_lo h_m₀_hi
  have hHM_ge_one : 1 ≤ H * M := one_le_mul_of_one_le_of_one_le hH hM
  let L : ℝ := H * C₁ ^ (-(1 : ℝ) / (E : ℝ)) * (H * M) ^ (-(F : ℝ) / (E : ℝ))
  have hL_pos : 0 < L := by
    dsimp only [L]
    exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hC₁_pos _))
      (Real.rpow_pos_of_pos (by linarith) _)
  have hL_le_H : L ≤ H := by
    have h1 : C₁ ^ (-(1 : ℝ) / (E : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hC₁_gt_one)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h2 : (H * M) ^ (-(F : ℝ) / (E : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hHM_ge_one
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    calc
      L = H * (C₁ ^ (-(1 : ℝ) / (E : ℝ)) * (H * M) ^ (-(F : ℝ) / (E : ℝ))) := by
        dsimp only [L]; ring
      _ ≤ H * (1 * 1) := by gcongr
      _ = H := by ring
  let P : Finset (ℤ × ℤ) :=
    ((Finset.Icc ⌈H⌉ ⌊2 * H⌋) ×ˢ (Finset.Icc ⌈M⌉ ⌊2 * M⌋)).filter
      (fun p => (p.2 : ℝ) * (p.1 : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α)
  have hP_coe : (P : Set (ℤ × ℤ)) =
      {p : ℤ × ℤ | H ≤ p.1 ∧ (p.1 : ℝ) ≤ 2 * H ∧ M ≤ p.2 ∧ (p.2 : ℝ) ≤ 2 * M ∧
        (p.2 : ℝ) * (p.1 : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α} := by
    ext ⟨h, m⟩
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Int.ceil_le, Int.le_floor, Set.mem_ofPred_eq]
    tauto
  have hcount_eq : OMA.S_mo_459833.count α H M h₀ m₀ = P.card := by
    unfold OMA.S_mo_459833.count
    rw [← hP_coe, Set.ncard_coe_finset]
  let H_set : Finset ℤ := P.image Prod.fst
  have hP_card_eq : P.card = H_set.card := by
    symm
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Int.ceil_le, Int.le_floor] at hp hq
    have hpow_pos : (0 : ℝ) < (p.1 : ℝ) ^ α :=
      Real.rpow_pos_of_pos (by linarith [hp.1.1.1]) α
    have hm_eq : (p.2 : ℝ) = (q.2 : ℝ) := by
      have hp_eq := hp.2
      have hq_eq := hq.2
      rw [← hpq] at hq_eq
      exact mul_right_cancel₀ (ne_of_gt hpow_pos) (hp_eq.trans hq_eq.symm)
    exact Prod.ext hpq (Int.cast_injective hm_eq)
  let N_int : ℕ := Nat.floor (H / L) + 1
  let B : ℕ → Finset ℤ := fun r =>
    H_set.filter (fun h => H + (r : ℝ) * L ≤ (h : ℝ) ∧ (h : ℝ) ≤ H + ((r : ℝ) + 1) * L)
  have hcover : H_set ⊆ (Finset.range N_int).biUnion B := by
    intro h hh
    have hh_mem : ∃ m : ℤ, (h, m) ∈ P := by
      rcases Finset.mem_image.mp hh with ⟨⟨h', m'⟩, hmem, rfl⟩
      exact ⟨m', hmem⟩
    rcases hh_mem with ⟨m, hm⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Int.ceil_le, Int.le_floor] at hm
    have hH_le_h : H ≤ (h : ℝ) := hm.1.1.1
    have hh_le_2H : (h : ℝ) ≤ 2 * H := hm.1.1.2
    let q : ℝ := ((h : ℝ) - H) / L
    have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hL_pos)
    have hq_le : q ≤ H / L := div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    let r : ℕ := Nat.floor q
    have hr_lt : r < N_int := by
      have : r ≤ Nat.floor (H / L) := Nat.floor_mono hq_le
      omega
    have hr_lo : (r : ℝ) ≤ q := Nat.floor_le hq_nonneg
    have hr_hi : q < (r : ℝ) + 1 := Nat.lt_floor_add_one q
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, Finset.mem_filter.mpr ⟨hh, ?_, ?_⟩⟩
    · have : (r : ℝ) * L ≤ (h : ℝ) - H := (le_div_iff₀ hL_pos).mp hr_lo
      linarith
    · have : (h : ℝ) - H < ((r : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp hr_hi
      linarith
  have hbucket_lt : ∀ r, (B r).card < K := by
    intro r
    by_contra hge
    have hle : K ≤ (B r).card := Nat.le_of_not_lt hge
    let emb : Fin (B r).card ↪o ℤ := (B r).orderEmbOfFin rfl
    let h_seq : Fin K → ℤ := fun i => emb ⟨i.1, lt_of_lt_of_le i.2 hle⟩
    have hh_mono : StrictMono h_seq := fun i₁ i₂ hlt => emb.strictMono hlt
    have hh_memB : ∀ i, h_seq i ∈ B r := fun i => Finset.orderEmbOfFin_mem (B r) rfl _
    have hh_memH : ∀ i, h_seq i ∈ H_set := fun i => (Finset.mem_filter.mp (hh_memB i)).1
    have hm_ex : ∀ i, ∃ m : ℤ, (h_seq i, m) ∈ P := fun i => by
      rcases Finset.mem_image.mp (hh_memH i) with ⟨⟨h', m'⟩, hmem, rfl⟩
      exact ⟨m', hmem⟩
    choose m_seq hm_seq using hm_ex
    have hh_lo : ∀ i, H ≤ (h_seq i : ℝ) := fun i =>
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hm_seq i)).1).1 |> fun x =>
        Int.ceil_le.mp x.1)
    have hh_hi : ∀ i, (h_seq i : ℝ) ≤ 2 * H := fun i =>
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hm_seq i)).1).1 |> fun x =>
        Int.le_floor.mp x.2)
    have hh_pos : ∀ i, 1 ≤ h_seq i := fun i => by
      have : (1 : ℝ) ≤ (h_seq i : ℝ) := le_trans hH (hh_lo i)
      exact_mod_cast this
    have heq_seq : ∀ i, (m_seq i : ℝ) * (h_seq i : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α :=
      fun i => (Finset.mem_filter.mp (hm_seq i)).2
    have hdet_ne :
        (Matrix.of (fun i j : Fin K => (h_seq i) ^ (a j) * (m_seq i) ^ (b j))).det ≠ 0 :=
      OMA.P_mo_459833.det_ne_zero hα_irr a b hab_inj
        (by exact_mod_cast (le_trans hH h_h₀_lo))
        (by exact_mod_cast (le_trans hM h_m₀_lo))
        h_seq m_seq hh_mono hh_pos heq_seq
    have hspan : ∀ i, (h_seq i : ℝ) - (h_seq ⟨0, by omega⟩ : ℝ) ≤ L := by
      intro i
      have hbi := (Finset.mem_filter.mp (hh_memB i)).2
      have hb0 := (Finset.mem_filter.mp (hh_memB ⟨0, by omega⟩)).2
      linarith
    have hdet_ub := OMA.P_mo_459833.abs_det_le hα hD rfl a b ha_le hb_le ha_sum hb_sum
      hH hM h_h₀_lo h_h₀_hi h_m₀_lo h_m₀_hi h_seq m_seq hh_mono hh_lo hh_hi heq_seq
      hL_pos hL_le_H hspan
    have hdet_ge_one : (1 : ℝ) ≤
        |((Matrix.of (fun i j : Fin K => (h_seq i) ^ (a j) * (m_seq i) ^ (b j))).det : ℝ)| := by
      exact_mod_cast Int.one_le_abs hdet_ne
    have hE_ne : (E : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hE_pos
    have hLH_pow : (L * H⁻¹) ^ E = C₁ ^ (-1 : ℝ) * (H * M) ^ (-(F : ℝ)) := by
      have hLH : L * H⁻¹ = C₁ ^ (-(1 : ℝ) / (E : ℝ)) * (H * M) ^ (-(F : ℝ) / (E : ℝ)) := by
        dsimp only [L]
        have hHne : H ≠ 0 := by linarith
        calc
          H * C₁ ^ (-(1 : ℝ) / (E : ℝ)) * (H * M) ^ (-(F : ℝ) / (E : ℝ)) * H⁻¹
              = (H * H⁻¹) * (C₁ ^ (-(1 : ℝ) / (E : ℝ)) * (H * M) ^ (-(F : ℝ) / (E : ℝ))) := by
                ring
          _ = C₁ ^ (-(1 : ℝ) / (E : ℝ)) * (H * M) ^ (-(F : ℝ) / (E : ℝ)) := by
                rw [mul_inv_cancel₀ hHne, one_mul]
      rw [hLH, mul_pow, ← Real.rpow_natCast (C₁ ^ (-(1 : ℝ) / (E : ℝ))) E,
        ← Real.rpow_natCast ((H * M) ^ (-(F : ℝ) / (E : ℝ))) E,
        ← Real.rpow_mul (le_of_lt hC₁_pos),
        ← Real.rpow_mul (by linarith : 0 ≤ H * M)]
      congr 2 <;> field_simp [hE_ne]
    have hHM_cancel : (H * M) ^ F * (H * M) ^ (-(F : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (H * M) F, ← Real.rpow_add (by linarith), add_neg_cancel,
        Real.rpow_zero]
    have hprod_lt : C_raw * (H * M) ^ F * (L * H⁻¹) ^ E < 1 := by
      rw [hLH_pow]
      calc
        C_raw * (H * M) ^ F * (C₁ ^ (-1 : ℝ) * (H * M) ^ (-(F : ℝ)))
            = C_raw * C₁⁻¹ * ((H * M) ^ F * (H * M) ^ (-(F : ℝ))) := by
              rw [Real.rpow_neg_one]; ring
        _ = C_raw / C₁ := by rw [hHM_cancel, mul_one, div_eq_mul_inv]
        _ < 1 := (div_lt_one hC₁_pos).mpr (by dsimp only [C₁]; linarith)
    dsimp only at hdet_ub
    change _ ≤ C_raw * (H * M) ^ F * (L * H⁻¹) ^ E at hdet_ub
    linarith
  have hH_card_le : H_set.card ≤ N_int * (K - 1) := by
    calc
      H_set.card ≤ ((Finset.range N_int).biUnion B).card := Finset.card_le_card hcover
      _ ≤ ∑ r ∈ Finset.range N_int, (B r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range N_int, (K - 1) := Finset.sum_le_sum fun r _ => by
        have := hbucket_lt r; omega
      _ = N_int * (K - 1) := by simp
  have hN_le : (N_int : ℝ) ≤ (C₁ ^ ((1 : ℝ) / (E : ℝ)) + 1) * (H * M) ^ ε := by
    have hfloor : (N_int : ℝ) ≤ H / L + 1 := by
      dsimp only [N_int]
      push_cast
      linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ H) (le_of_lt hL_pos))]
    have hHL : H / L = C₁ ^ ((1 : ℝ) / (E : ℝ)) * (H * M) ^ ((F : ℝ) / (E : ℝ)) := by
      dsimp only [L]
      have hHne : H ≠ 0 := by linarith
      rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg (le_of_lt hC₁_pos),
        ← Real.rpow_neg (by linarith : 0 ≤ H * M)]
      have he1 : -(-(1 : ℝ) / (E : ℝ)) = (1 : ℝ) / (E : ℝ) := by ring
      have he2 : -(-(F : ℝ) / (E : ℝ)) = (F : ℝ) / (E : ℝ) := by ring
      rw [he1, he2]
      calc
        H * (H⁻¹ * C₁ ^ ((1 : ℝ) / (E : ℝ)) * (H * M) ^ ((F : ℝ) / (E : ℝ)))
            = (H * H⁻¹) * (C₁ ^ ((1 : ℝ) / (E : ℝ)) * (H * M) ^ ((F : ℝ) / (E : ℝ))) := by ring
        _ = C₁ ^ ((1 : ℝ) / (E : ℝ)) * (H * M) ^ ((F : ℝ) / (E : ℝ)) := by
            rw [mul_inv_cancel₀ hHne, one_mul]
    have hpow1 : (H * M) ^ ((F : ℝ) / (E : ℝ)) ≤ (H * M) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hHM_ge_one hF_div_E
    have hpow2 : (1 : ℝ) ≤ (H * M) ^ ε := Real.one_le_rpow hHM_ge_one (le_of_lt hε)
    calc
      (N_int : ℝ) ≤ H / L + 1 := hfloor
      _ = C₁ ^ ((1 : ℝ) / (E : ℝ)) * (H * M) ^ ((F : ℝ) / (E : ℝ)) + 1 := by rw [hHL]
      _ ≤ C₁ ^ ((1 : ℝ) / (E : ℝ)) * (H * M) ^ ε + (H * M) ^ ε := by
        gcongr
      _ = (C₁ ^ ((1 : ℝ) / (E : ℝ)) + 1) * (H * M) ^ ε := by ring
  have hcount_real : (OMA.S_mo_459833.count α H M h₀ m₀ : ℝ) ≤ (N_int : ℝ) * (K - 1 : ℝ) := by
    rw [hcount_eq, hP_card_eq]
    have h1 : (H_set.card : ℝ) ≤ (N_int : ℝ) * ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hH_card_le
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  calc
    (OMA.S_mo_459833.count α H M h₀ m₀ : ℝ)
        ≤ (N_int : ℝ) * (K - 1 : ℝ) := hcount_real
    _ ≤ ((C₁ ^ ((1 : ℝ) / (E : ℝ)) + 1) * (H * M) ^ ε) * (K - 1 : ℝ) := by
      gcongr
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      linarith
    _ = (K - 1 : ℝ) * (C₁ ^ ((1 : ℝ) / (E : ℝ)) + 1) * (H * M) ^ ε := by ring
