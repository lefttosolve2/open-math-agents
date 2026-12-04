import OMAStatements.S_mo_202089
import Mathlib

namespace OMA.X_mo_202089
open OMA.S_mo_202089 Finset

theorem col_card {m n : ℕ} (E : Finset (Fin m × Fin n)) (c : Fin n) :
    (E.filter (fun p => p.2 = c)).card = (univ.filter (fun r => (r, c) ∈ E)).card := by
  apply card_bij (fun p _ => p.1)
  · intro p hp; simp only [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_⟩
    have : p = (p.1, c) := Prod.ext rfl hp.2
    rw [← this]; exact hp.1
  · intro p hp q hq h
    simp only [mem_filter] at hp hq
    exact Prod.ext h (hp.2.trans hq.2.symm)
  · intro r hr; simp only [mem_filter] at hr
    exact ⟨(r, c), by simp [hr.2], rfl⟩

theorem dc {m n s t : ℕ} (E : Finset (Fin m × Fin n)) (hE : ¬ HasSubboard E s t) :
    ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s ≤ (t - 1) * Nat.choose m s := by
  have h1 : ∀ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s =
      ∑ S ∈ powersetCard s (univ : Finset (Fin m)),
        if S ⊆ univ.filter (fun r => (r, c) ∈ E) then 1 else 0 := by
    intro c
    rw [col_card, ← card_powersetCard, sum_boole]
    congr 1
    ext S
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
  have h2 : ∀ S ∈ powersetCard s (univ : Finset (Fin m)),
      (∑ c : Fin n, if S ⊆ univ.filter (fun r => (r, c) ∈ E) then 1 else 0) ≤ t - 1 := by
    intro S hS
    rw [sum_boole]
    by_contra hlt
    push Not at hlt
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (s := univ.filter
      (fun c : Fin n => S ⊆ univ.filter (fun r => (r, c) ∈ E))) (n := t) (by simp at hlt ⊢; omega)
    apply hE
    refine ⟨S, B, (mem_powersetCard.mp hS).2, hBc, ?_⟩
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have := (mem_filter.mp (hB hp2)).2 hp1
    simpa using this
  calc ∑ S ∈ powersetCard s (univ : Finset (Fin m)),
        (∑ c : Fin n, if S ⊆ univ.filter (fun r => (r, c) ∈ E) then 1 else 0)
      ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin m)), (t - 1) := sum_le_sum h2
    _ = (t - 1) * Nat.choose m s := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]


theorem card_sum {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    E.card = ∑ c : Fin n, (E.filter (fun p => p.2 = c)).card :=
  card_eq_sum_card_fiberwise (fun p _ => mem_univ p.2)

theorem ypow (d s : ℕ) (hs : 1 ≤ s) :
    (max ((d : ℝ) - ((s : ℝ) - 1)) 0) ^ s ≤ (s.factorial : ℝ) * (d.choose s : ℝ) := by
  by_cases h : s ≤ d + 1
  · have e : max ((d : ℝ) - ((s : ℝ) - 1)) 0 = ((d + 1 - s : ℕ) : ℝ) := by
      have hsd : (s:ℝ) ≤ d + 1 := by exact_mod_cast h
      rw [max_eq_left (by linarith)]
      rw [Nat.cast_sub h]; push_cast; ring
    rw [e]
    have := Nat.pow_sub_le_descFactorial d s
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  · have e : max ((d : ℝ) - ((s : ℝ) - 1)) 0 = 0 := by
      rw [max_eq_right]
      have : (d:ℝ) + 1 < s := by exact_mod_cast (by omega : d + 1 < s)
      linarith
    rw [e, zero_pow (by omega)]
    positivity

theorem kst {m n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n))
    (hE : ¬ HasSubboard E s t) :
    (E.card : ℝ) ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
      ((s : ℝ) - 1) * (n : ℝ) := by
  have ht1' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hs1' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht1 : (0:ℝ) ≤ (t:ℝ) - 1 := by linarith
  have hs1 : (0:ℝ) ≤ (s:ℝ) - 1 := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : E.card = 0 := by
      rw [card_sum]; simp
    rw [this]; simp only [Nat.cast_zero]
    have : 0 ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (0 : ℝ) ^ (1 - 1 / (s : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht1 _) (Nat.cast_nonneg _)) (Real.rpow_nonneg le_rfl _)
    linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  set y : Fin n → ℝ := fun c => max ((d c : ℝ) - ((s : ℝ) - 1)) 0 with hy
  have hE_sum : (E.card : ℝ) = ∑ c, (d c : ℝ) := by rw [card_sum]; push_cast; rfl
  have hy0 : ∀ c, 0 ≤ y c := fun c => le_max_right _ _
  have hsumy : (E.card : ℝ) - ((s:ℝ) - 1) * n ≤ ∑ c, y c := by
    rw [hE_sum]
    have : ∑ c, ((d c : ℝ) - ((s:ℝ) - 1)) ≤ ∑ c, y c :=
      Finset.sum_le_sum (fun c _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hdc := dc E hE
  have hpow : ∑ c, y c ^ s ≤ ((t:ℝ) - 1) * (m:ℝ) ^ s := by
    calc ∑ c, y c ^ s ≤ ∑ c, (s.factorial : ℝ) * ((d c).choose s : ℝ) :=
          Finset.sum_le_sum (fun c _ => ypow (d c) s hs)
      _ = (s.factorial : ℝ) * ((∑ c, (d c).choose s : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ (s.factorial : ℝ) * (((t - 1) * m.choose s : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hdc
      _ = ((t:ℝ) - 1) * ((s.factorial * m.choose s : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub ht]; ring
      _ ≤ ((t:ℝ) - 1) * (m:ℝ) ^ s := by
          apply mul_le_mul_of_nonneg_left _ ht1
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact_mod_cast Nat.descFactorial_le_pow m s
  set Y := (∑ c, y c) / n with hY
  have hYnn : 0 ≤ Y := div_nonneg (Finset.sum_nonneg (fun c _ => hy0 c)) hnR.le
  have hmean : Y ^ s ≤ ((t:ℝ) - 1) * (m:ℝ) ^ s / n := by
    have := Real.pow_arith_mean_le_arith_mean_pow (s := (univ : Finset (Fin n)))
      (fun _ => 1 / (n:ℝ)) y (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun c _ => hy0 c) s
    rw [← Finset.mul_sum, ← Finset.mul_sum] at this
    calc Y ^ s = (1 / (n:ℝ) * ∑ c, y c) ^ s := by rw [hY]; ring
      _ ≤ 1 / (n:ℝ) * ∑ c, y c ^ s := this
      _ ≤ 1 / (n:ℝ) * (((t:ℝ) - 1) * (m:ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((t:ℝ) - 1) * (m:ℝ) ^ s / n := by ring
  set Z := ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) / (n : ℝ) ^ (1 / (s : ℝ)) with hZ
  have hnpos : 0 < (n : ℝ) ^ (1 / (s : ℝ)) := Real.rpow_pos_of_pos hnR _
  have hZnn : 0 ≤ Z := div_nonneg (mul_nonneg (Real.rpow_nonneg ht1 _) (Nat.cast_nonneg _)) hnpos.le
  have hZpow : Z ^ s = ((t:ℝ) - 1) * (m:ℝ) ^ s / n := by
    rw [hZ, div_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow ht1 (by omega),
      Real.rpow_inv_natCast_pow hnR.le (by omega)]
  have hYZ : Y ≤ Z := by
    rw [← pow_le_pow_iff_left₀ hYnn hZnn (by omega : s ≠ 0), hZpow]; exact hmean
  have hnZ : (n:ℝ) * Z = ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
    rw [hZ, Real.rpow_sub hnR, Real.rpow_one]
    field_simp
  have : ∑ c, y c = n * Y := by rw [hY]; field_simp
  have h3 : (n:ℝ) * Y ≤ n * Z := mul_le_mul_of_nonneg_left hYZ hnR.le
  linarith


theorem swap_no {m n s t : ℕ} (E : Finset (Fin m × Fin n)) (hE : ¬ HasSubboard E s t) :
    ¬ HasSubboard (E.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding) t s := by
  rintro ⟨A, B, hA, hB, hAB⟩
  apply hE
  refine ⟨B, A, hB, hA, ?_⟩
  intro p hp
  rw [mem_product] at hp
  have : (p.2, p.1) ∈ E.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding :=
    hAB (mem_product.mpr ⟨hp.2, hp.1⟩)
  rw [Finset.mem_map_equiv] at this
  simpa using this

theorem kst_dual {m n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n))
    (hE : ¬ HasSubboard E s t) :
    (E.card : ℝ) ≤ ((s : ℝ) - 1) ^ (1 / (t : ℝ)) * (n : ℝ) * (m : ℝ) ^ (1 - 1 / (t : ℝ)) +
      ((t : ℝ) - 1) * (m : ℝ) := by
  have := kst ht hs _ (swap_no E hE)
  rwa [Finset.card_map] at this

theorem row_card {m n : ℕ} (E : Finset (Fin m × Fin n)) (r : Fin m) :
    (E.filter (fun p => p.1 = r)).card = (univ.filter (fun c => (r, c) ∈ E)).card := by
  apply card_bij (fun p _ => p.2)
  · intro p hp; simp only [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_⟩
    have : p = (r, p.2) := Prod.ext hp.2 rfl
    rw [← this]; exact hp.1
  · intro p hp q hq h
    simp only [mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
  · intro c hc; simp only [mem_filter] at hc
    exact ⟨(r, c), by simp [hc.2], rfl⟩

theorem part1 : ∀ m n t : ℕ, 1 ≤ t → t ≤ n →
      (∀ E : Finset (Fin m × Fin n), m * (t - 1) < E.card → HasSubboard E 1 t) ∧
      (∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ HasSubboard E 1 t) := by
  intro m n t ht htn
  refine ⟨fun E hE => ?_, ?_⟩
  · have hmaps : ∀ p ∈ E, (fun p : Fin m × Fin n => p.1) p ∈ (univ : Finset (Fin m)) :=
      fun p _ => mem_univ _
    obtain ⟨r, -, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
      (by rw [card_univ, Fintype.card_fin]; exact hE)
    rw [row_card] at hr
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (show t ≤ (univ.filter (fun c => (r, c) ∈ E)).card by omega)
    refine ⟨{r}, B, card_singleton r, hBc, ?_⟩
    intro p hp
    rw [mem_product, mem_singleton] at hp
    have := hB hp.2
    rw [mem_filter] at this
    have e : p = (r, p.2) := Prod.ext hp.1 rfl
    rw [e]; exact this.2
  · have hle : t - 1 ≤ n := by omega
    set B0 : Finset (Fin n) := (univ : Finset (Fin (t - 1))).map (Fin.castLEEmb hle) with hB0
    have hB0c : B0.card = t - 1 := by rw [hB0, card_map, card_univ, Fintype.card_fin]
    refine ⟨univ ×ˢ B0, by rw [card_product, card_univ, Fintype.card_fin, hB0c], ?_⟩
    rintro ⟨A, B, hA, hB, hAB⟩
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    have hsub : B ⊆ B0 := by
      intro b hb
      have := hAB (show (a, b) ∈ A ×ˢ B from mem_product.mpr ⟨ha, hb⟩)
      rw [mem_product] at this
      exact this.2
    have := card_le_card hsub
    omega

theorem reiman : ∀ m n : ℕ, 0 < n →
      ∀ E : Finset (Fin m × Fin n), ¬ HasSubboard E 2 2 →
        (E.card : ℝ) ≤
          ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  intro m n hn E hE
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdc := dc E hE
  set d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  have hE_sum : (E.card : ℝ) = ∑ c, (d c : ℝ) := by rw [card_sum]; push_cast; rfl
  have h1 : ∑ c, ((d c : ℝ) * ((d c : ℝ) - 1) / 2) ≤ 1 * ((m:ℝ) * ((m:ℝ) - 1) / 2) := by
    have : ((∑ c, (d c).choose 2 : ℕ) : ℝ) ≤ (((2 - 1) * m.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hdc
    push_cast [Nat.cast_choose_two] at this
    simpa using this
  have hmm : 0 ≤ (m:ℝ) * ((m:ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have : (1:ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  set e : ℝ := (E.card : ℝ) with he
  have h2 : ∑ c, (d c : ℝ) ^ 2 ≤ e + (m:ℝ) * ((m:ℝ) - 1) := by
    have : ∑ c, ((d c : ℝ) * ((d c : ℝ) - 1) / 2) = (∑ c, (d c : ℝ) ^ 2 - ∑ c, (d c : ℝ)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      congr 1; funext c; ring
    rw [this] at h1
    rw [hE_sum]; linarith
  have hcs : (∑ c, (d c : ℝ)) ^ 2 ≤ (univ : Finset (Fin n)).card * ∑ c, (d c : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [card_univ, Fintype.card_fin, ← hE_sum] at hcs
  have hq : e ^ 2 ≤ (n:ℝ) * (e + (m:ℝ) * ((m:ℝ) - 1)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left h2 hnR.le)
  have harg : 0 ≤ 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
    have : 0 ≤ 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := div_nonneg (by nlinarith) hnR.le
    linarith
  set R := Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := Real.sq_sqrt harg
  have hnR2 : (n:ℝ) * R ^ 2 = n + 4 * ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [hR2]; field_simp
  by_contra hlt
  push Not at hlt
  have h3 : (n:ℝ) * R < 2 * e - n := by linarith
  have h4 : ((n:ℝ) * R) ^ 2 < (2 * e - n) ^ 2 := by
    have : 0 ≤ (n:ℝ) * R := mul_nonneg hnR.le hR0
    nlinarith
  have h5 : ((n:ℝ) * R) ^ 2 = n * (n + 4 * ((m : ℝ) * ((m : ℝ) - 1))) := by
    rw [mul_pow, sq (n:ℝ), mul_assoc, hnR2]
  nlinarith

def ok (a b : Fin 7) : Prop := (b.val + 7 - a.val) % 7 = 0 ∨ (b.val + 7 - a.val) % 7 = 1 ∨
  (b.val + 7 - a.val) % 7 = 3

instance (a b : Fin 7) : Decidable (ok a b) := by unfold ok; infer_instance

theorem fano_no : ∀ a1 a2 b1 b2 : Fin 7, a1 ≠ a2 → b1 ≠ b2 → ok a1 b1 → ok a1 b2 → ok a2 b1 →
    ¬ ok a2 b2 := by decide

def Fano : Finset (Fin 7 × Fin 7) := univ.filter (fun p => ok p.1 p.2)

theorem fano_card : Fano.card = 21 := by decide

theorem fano_ex : ∃ E : Finset (Fin 7 × Fin 7), E.card = 21 ∧ ¬ HasSubboard E 2 2 := by
  refine ⟨Fano, fano_card, ?_⟩
  rintro ⟨A, B, hA, hB, hAB⟩
  obtain ⟨a1, a2, ha, rfl⟩ := card_eq_two.mp hA
  obtain ⟨b1, b2, hb, rfl⟩ := card_eq_two.mp hB
  have mem : ∀ a ∈ ({a1, a2} : Finset (Fin 7)), ∀ b ∈ ({b1, b2} : Finset (Fin 7)), ok a b := by
    intro a hai b hbi
    have := hAB (show (a, b) ∈ ({a1, a2} : Finset (Fin 7)) ×ˢ ({b1, b2} : Finset (Fin 7)) from mem_product.mpr ⟨hai, hbi⟩)
    simp only [Fano, mem_filter] at this
    exact this.2
  exact fano_no a1 a2 b1 b2 ha hb (mem a1 (by simp) b1 (by simp)) (mem a1 (by simp) b2 (by simp))
    (mem a2 (by simp) b1 (by simp)) (mem a2 (by simp) b2 (by simp))

theorem fano_up : ∀ E : Finset (Fin 7 × Fin 7), 22 ≤ E.card → HasSubboard E 2 2 := by
  intro E hE
  by_contra h
  have := reiman 7 7 (by norm_num) E h
  have h25 : (1 + 4 * ((7:ℕ) : ℝ) * (((7:ℕ) : ℝ) - 1) / ((7:ℕ) : ℝ)) = 5 ^ 2 := by norm_num
  rw [h25, Real.sqrt_sq (by norm_num)] at this
  have h22 : (22:ℝ) ≤ E.card := by exact_mod_cast hE
  norm_num at this
  linarith

end OMA.X_mo_202089

open OMA.X_mo_202089 in
theorem OMA.solution : type_of% @OMA.S_mo_202089.main :=
  ⟨part1, fun _ _ _ _ hs ht E hE => ⟨dc E hE, kst hs ht E hE, kst_dual hs ht E hE⟩, reiman,
    fano_up, fano_ex⟩
