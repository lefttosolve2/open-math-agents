import OMAStatements.S_mo_327692
import Mathlib

/-!
# Proof of mo-327692

Computes the number of words of length `N` in `gen 0, gen 1` reducing to `1` in
`DihedralGroup 3` by parity and a two-step recurrence:
* Odd-length products are reflections (`DihedralGroup.sr _`), so the count is `0`.
* Even-length products are rotations (`DihedralGroup.r _`), and peeling off the
  first two letters gives `count (N + 2) 1 = count N 1 + 2 ^ N`, whence
  `3 * count (2 * m) 1 = 4 ^ m + 2`.
* Expresses `(1 - X^2)⁻¹` and `(1 - 4 * X^2)⁻¹` via explicit inverse power series
  and matches coefficients.
-/

namespace OMA.P_mo_327692

open OMA.S_mo_327692 PowerSeries

private def wordProd {N : ℕ} (w : Fin N → Fin 2) : DihedralGroup 3 :=
  (List.ofFn fun i => gen (w i)).prod

def count (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = g).card

private def splitEquiv (N : ℕ) : (Fin (N + 1) → Fin 2) ≃ Fin 2 × (Fin N → Fin 2) where
  toFun w := (w 0, fun i => w i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    ext i
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    ext
    · rfl
    · rfl

private lemma wordProd_split {N : ℕ} (w : Fin (N + 1) → Fin 2) :
    wordProd w = gen (w 0) * wordProd (fun i => w i.succ) := by
  simp [wordProd, List.ofFn_succ, List.prod_cons]

private lemma wordProd_parity (N : ℕ) (w : Fin N → Fin 2) :
    (Even N → ∃ k : ZMod 3, wordProd w = DihedralGroup.r k) ∧
    (Odd N → ∃ k : ZMod 3, wordProd w = DihedralGroup.sr k) := by
  induction N with
  | zero =>
      refine ⟨fun _ => ⟨0, ?_⟩, fun h => False.elim (Nat.not_odd_zero h)⟩
      simp [wordProd, DihedralGroup.r_zero]
  | succ n ih =>
      rw [wordProd_split]
      rcases ih (fun i => w i.succ) with ⟨ihe, iho⟩
      constructor
      · intro hn
        have hodd : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hn)
        rcases iho hodd with ⟨k, hk⟩
        rw [hk, gen, DihedralGroup.sr_mul_sr]
        exact ⟨_, rfl⟩
      · intro hn
        have heven : Even n := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hn)
        rcases ihe heven with ⟨k, hk⟩
        rw [hk, gen, DihedralGroup.sr_mul_r]
        exact ⟨_, rfl⟩

lemma count_odd {N : ℕ} (hN : Odd N) : count N 1 = 0 := by
  rw [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h1
  rcases (wordProd_parity N w).2 hN with ⟨k, hk⟩
  rw [h1] at hk
  exact absurd hk (by simp [← DihedralGroup.r_zero])

private lemma r_cases (k : ZMod 3) :
    DihedralGroup.r k = 1 ∨
    DihedralGroup.r k = gen 0 * gen 1 ∨
    DihedralGroup.r k = gen 1 * gen 0 := by
  revert k
  decide

private lemma r_distinct :
    (1 : DihedralGroup 3) ≠ gen 0 * gen 1 ∧
    (1 : DihedralGroup 3) ≠ gen 1 * gen 0 ∧
    gen 0 * gen 1 ≠ gen 1 * gen 0 := by
  decide

private lemma gen_mul_id :
    gen 0 * gen 0 = 1 ∧
    gen 1 * gen 1 = 1 ∧
    (gen 0 * gen 1) * (gen 1 * gen 0) = 1 ∧
    (gen 1 * gen 0) * (gen 0 * gen 1) = 1 := by
  decide

private lemma count_even_sum {N : ℕ} (hN : Even N) :
    count N 1 + count N (gen 0 * gen 1) + count N (gen 1 * gen 0) = 2 ^ N := by
  have h12 : Disjoint
      (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = 1)
      (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 0 * gen 1) := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    exact r_distinct.1 (h1.symm.trans h2)
  have h12_3 : Disjoint
      ((Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = 1) ∪
       (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 0 * gen 1))
      (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 1 * gen 0) := by
    rw [Finset.disjoint_left]
    intro w hw h3
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw h3
    rcases hw with h1 | h2
    · exact r_distinct.2.1 (h1.symm.trans h3)
    · exact r_distinct.2.2 (h2.symm.trans h3)
  have hunion :
      ((Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = 1) ∪
       (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 0 * gen 1)) ∪
      (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 1 * gen 0) = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases (wordProd_parity N w).1 hN with ⟨k, hk⟩
    rw [hk]
    rcases r_cases k with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  calc
    count N 1 + count N (gen 0 * gen 1) + count N (gen 1 * gen 0)
        = ((Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = 1) ∪
           (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 0 * gen 1) ∪
           (Finset.univ.filter fun w : Fin N → Fin 2 => wordProd w = gen 1 * gen 0)).card := by
          rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12]; rfl
    _ = (Finset.univ : Finset (Fin N → Fin 2)).card := by rw [hunion]
    _ = 2 ^ N := by simp

private def split2Equiv (N : ℕ) : (Fin (N + 2) → Fin 2) ≃ (Fin 2 × Fin 2) × (Fin N → Fin 2) :=
  (splitEquiv (N + 1)).trans ((Equiv.prodCongr (Equiv.refl (Fin 2)) (splitEquiv N)).trans
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin N → Fin 2)).symm)

private lemma count_succ_succ (N : ℕ) (hN : Even N) :
    count (N + 2) 1 = count N 1 + 2 ^ N := by
  let S : Finset ((Fin 2 × Fin 2) × (Fin N → Fin 2)) :=
    Finset.univ.filter fun p => gen p.1.1 * gen p.1.2 * wordProd p.2 = 1
  have hcard : count (N + 2) 1 = S.card := by
    refine Finset.card_bij (fun w _ => split2Equiv N w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw ⊢
      change (gen (w 0) * gen (w 1) * wordProd (fun i => w i.succ.succ)) = 1
      have h1 : w 1 = w (Fin.succ 0) := rfl
      rw [h1, mul_assoc, ← wordProd_split (fun i => w i.succ), ← wordProd_split w]
      exact hw
    · intro a _ b _ h
      exact (split2Equiv N).injective h
    · intro p hp
      refine ⟨(split2Equiv N).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (split2Equiv N).apply_symm_apply p⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h0 : ((split2Equiv N).symm p) 0 = p.1.1 := rfl
      have h1 : ((split2Equiv N).symm p) (Fin.succ 0) = p.1.2 := rfl
      have htail : (fun i => ((split2Equiv N).symm p) i.succ.succ) = p.2 := by
        ext i; rfl
      rw [wordProd_split, wordProd_split, h0, h1, htail, ← mul_assoc]
      exact hp
  have hS : S.card = ∑ q : Fin 2 × Fin 2,
      (Finset.univ.filter fun w : Fin N → Fin 2 => gen q.1 * gen q.2 * wordProd w = 1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simpa [S] using hp
    · intro a _ b _ h
      cases a; cases b; simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      cases eq_of_heq h2
      rfl
    · intro ⟨q, w⟩ hw
      exact ⟨(q, w), by simpa [S] using hw, rfl⟩
  have hfilter (g h : DihedralGroup 3) (hgh : g * h = 1) (hrev : h * g = 1) :
      (Finset.univ.filter fun w : Fin N → Fin 2 => g * wordProd w = 1).card = count N h := by
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw; calc wordProd w = 1 * wordProd w := (one_mul _).symm
        _ = (h * g) * wordProd w := by rw [hrev]
        _ = h * (g * wordProd w) := mul_assoc _ _ _
        _ = h := by rw [hw, mul_one]
    · intro hw; rw [hw, hgh]
  have hsum_f : (∑ q : Fin 2 × Fin 2,
      (Finset.univ.filter fun w : Fin N → Fin 2 => gen q.1 * gen q.2 * wordProd w = 1).card) =
      count N 1 + count N (gen 1 * gen 0) + count N (gen 0 * gen 1) + count N 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hfilter (gen 0 * gen 0) 1 (by simp [gen_mul_id.1]) (by simp [gen_mul_id.1])]
    rw [hfilter (gen 0 * gen 1) (gen 1 * gen 0) gen_mul_id.2.2.1 gen_mul_id.2.2.2]
    rw [hfilter (gen 1 * gen 0) (gen 0 * gen 1) gen_mul_id.2.2.2 gen_mul_id.2.2.1]
    rw [hfilter (gen 1 * gen 1) 1 (by simp [gen_mul_id.2.1]) (by simp [gen_mul_id.2.1])]
    ring
  rw [hcard, hS, hsum_f]
  have heven := count_even_sum hN
  omega

lemma count_even_formula (m : ℕ) : 3 * count (2 * m) 1 = 4 ^ m + 2 := by
  induction m with
  | zero =>
      have h0 : count 0 1 = 1 := by
        rw [count]
        have : (Finset.univ.filter fun w : Fin 0 → Fin 2 => wordProd w = 1) = Finset.univ := by
          ext w
          simp [wordProd]
        rw [this]
        simp
      rw [mul_zero, h0]
      norm_num
  | succ m ih =>
      have hev : Even (2 * m) := even_two_mul m
      have hstep := count_succ_succ (2 * m) hev
      have hpow : (2 : ℕ) ^ (2 * m) = 4 ^ m := by
        rw [pow_mul]
        norm_num
      have : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [this, hstep, hpow]
      have h4 : (4 : ℕ) ^ (m + 1) = 4 * 4 ^ m := by ring
      omega

noncomputable def geom2 (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then c ^ (n / 2) else 0

private lemma coeff_sub_CX2 (c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) =
      if k = 0 then 1 else if k = 2 then -c else 0 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h0 h2
  · subst h0; simp at h2
  · simp
  · simp
  · simp

private lemma geom2_mul (c : ℚ) :
    geom2 c * (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  rcases n with _ | _ | m
  · simp [geom2, PowerSeries.coeff_mk, coeff_sub_CX2]
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp [geom2, PowerSeries.coeff_mk, coeff_sub_CX2]
  · have hzero :
        ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 2), p ≠ (m + 2, 0) → p ≠ (m, 2) →
          PowerSeries.coeff p.1 (geom2 c) *
            PowerSeries.coeff p.2 (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by
      intro p hp h1 h2
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_sub_CX2]
      split_ifs with hp0 hp2
      · exact False.elim (h1 (Prod.ext (by omega) hp0))
      · exact False.elim (h2 (Prod.ext (by omega) hp2))
      · ring
    have hsplit :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 2),
          PowerSeries.coeff p.1 (geom2 c) *
            PowerSeries.coeff p.2 (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)) =
        PowerSeries.coeff (m + 2) (geom2 c) *
            PowerSeries.coeff 0 (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) +
          PowerSeries.coeff m (geom2 c) *
            PowerSeries.coeff 2 (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) := by
      have hm1 : (m + 2, 0) ∈ Finset.HasAntidiagonal.antidiagonal (m + 2) := by simp
      have hm2 : (m, 2) ∈ Finset.HasAntidiagonal.antidiagonal (m + 2) := by simp
      have hne : (m, 2) ≠ (m + 2, 0) := by simp
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, hm2⟩)]
      have hrest :
          ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal (m + 2)).erase (m + 2, 0)).erase (m, 2),
            PowerSeries.coeff p.1 (geom2 c) *
              PowerSeries.coeff p.2 (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro p hp
        simp only [Finset.mem_erase] at hp
        exact hzero p hp.2.2 hp.2.1 hp.1
      rw [hrest, add_zero]
    rw [hsplit]
    simp only [geom2, PowerSeries.coeff_mk, coeff_sub_CX2]
    by_cases hm : Even m
    · have hm2 : Even (m + 2) := by simpa [Nat.even_add] using hm
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      simp [hm, hm2, hdiv, pow_succ]
    · have hm2 : ¬ Even (m + 2) := by simpa [Nat.even_add] using hm
      simp [hm, hm2]

lemma geom2_eq_inv (c : ℚ) :
    geom2 c = (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ := by
  have hmul : geom2 c * (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) = 1 :=
    geom2_mul c
  have hinv : (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) *
      (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [map_sub, map_mul, map_one, map_pow, PowerSeries.constantCoeff_X]
      simp)
  calc
    geom2 c = geom2 c * 1 := (mul_one _).symm
    _ = geom2 c * ((1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) *
          (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by rw [hinv]
    _ = (geom2 c * (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)) *
          (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ := by rw [mul_assoc]
    _ = (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ := by rw [hmul, one_mul]

end OMA.P_mo_327692

theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  change (PowerSeries.mk fun N : ℕ => ((OMA.P_mo_327692.count N 1 : ℕ) : ℚ)) =
    PowerSeries.C (1 / 3 : ℚ) *
      (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
        (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹)
  have hg1 := OMA.P_mo_327692.geom2_eq_inv 1
  have hg4 := OMA.P_mo_327692.geom2_eq_inv 4
  have hC1 : PowerSeries.C (1 : ℚ) = 1 := map_one _
  have hC4 : PowerSeries.C (4 : ℚ) = 4 := map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4
  rw [hC1, one_mul] at hg1
  rw [hC4] at hg4
  have hC2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 :=
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2).symm
  rw [← hg1, ← hg4, hC2]
  ext N
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul]
  simp only [OMA.P_mo_327692.geom2, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | hodd
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hm : (m + m) / 2 = m := by omega
    have hcnt := OMA.P_mo_327692.count_even_formula m
    have h2m : 2 * m = m + m := by ring
    rw [h2m] at hcnt
    have hcntQ : (3 : ℚ) * (OMA.P_mo_327692.count (m + m) 1 : ℚ) = (4 : ℚ) ^ m + 2 := by
      exact_mod_cast hcnt
    simp only [hev, ↓reduceIte, hm, one_pow]
    linarith
  · have hnev : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
    have hcnt := OMA.P_mo_327692.count_odd hodd
    simp [hnev, hcnt]
