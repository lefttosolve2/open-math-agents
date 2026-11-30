import OMAStatements.S_mo_501598
open Filter Real Finset MeasureTheory Polynomial
open scoped Topology BigOperators
open OMA.S_mo_501598
namespace OMA_mo_501598_proof
def champStart (L:ℕ):ℕ:=(L - 2) * 2 ^ (L - 1) + 2
lemma binDigits_length_pos (m:ℕ) : 1 <= (binDigits m).length := by
  unfold binDigits
  split_ifs with h
  · simp
  · rw [List.length_reverse, Nat.length_digits 2 m (by norm_num) h]
    omega
lemma binDigits_length_of_pow {L m : ℕ} (hL : 1 <= L) (hlo : 2 ^ (L - 1) <= m) (hhi : m < 2 ^ L) :
    (binDigits m).length = L := by
  have hm : m ≠ 0 := by
    have : 0 < 2 ^ (L - 1) := by positivity
    omega
  unfold binDigits
  rw [if_neg hm, List.length_reverse, Nat.length_digits 2 m (by norm_num) hm]
  have hlog : Nat.log 2 m = L - 1 := by
    apply le_antisymm
    · have : Nat.log 2 m < L := (Nat.log_lt_iff_lt_pow (by norm_num) hm).mpr hhi
      omega
    · exact (Nat.le_log_iff_pow_le (by norm_num) hm).mpr hlo
  omega
lemma flatMap_binDigits_length_pow (L:ℕ) (hL : 2 <= L) :
    ((List.range (2 ^ (L - 1))).flatMap binDigits).length = champStart L := by
  induction L, hL using Nat.le_induction with
  | base =>
    decide
  | succ L hL ih =>
    have hpow : 2 ^ (L + 1 - 1) = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      cases L with
      | zero => omega
      | succ k => simp [pow_succ, mul_two]
    rw [hpow, List.range_add, List.flatMap_append, List.length_append, ih]
    have hlen : ((List.range (2 ^ (L - 1))).map (2 ^ (L - 1) + ·) |>.flatMap binDigits).length =
        L * 2 ^ (L - 1) := by
      rw [List.length_flatMap, List.map_map]
      have hconst : ((List.range (2 ^ (L - 1))).map ((fun a => (binDigits a).length) ∘ (2 ^ (L - 1) + ·))) =
          List.replicate (2 ^ (L - 1)) L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_replicate]
          have hi : i < 2 ^ (L - 1) := by simpa using h2
          refine binDigits_length_of_pow (by omega) (by omega) ?_
          have h2L : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
            cases L with
            | zero => omega
            | succ k => simp [pow_succ, mul_two]
          omega
      rw [hconst, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hlen]
    unfold champStart
    have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
      cases L with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    rw [show L + 1 - 2 = L - 1 by omega, show L + 1 - 1 = L by omega, h2L]
    have hL2 : L - 1 = (L - 2) + 1 := by omega
    have hLmul : L * 2 ^ (L - 1) = ((L - 2) + 2) * 2 ^ (L - 1) := by congr 1; omega
    rw [hLmul, hL2]
    ring
lemma flatMap_binDigits_length_block {L q : ℕ} (hL : 2 <= L) (hq : q <= 2 ^ (L - 1)) :
    ((List.range (2 ^ (L - 1) + q)).flatMap binDigits).length = champStart L + q * L := by
  rw [List.range_add, List.flatMap_append, List.length_append, flatMap_binDigits_length_pow L hL]
  congr 1
  rw [List.length_flatMap, List.map_map]
  have hconst : ((List.range q).map ((fun a => (binDigits a).length) ∘ (2 ^ (L - 1) + ·))) =
      List.replicate q L := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_replicate]
      have hi : i < q := by simpa using h2
      refine binDigits_length_of_pow (by omega) (by omega) ?_
      have h2L : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
        cases L with
        | zero => omega
        | succ k => simp [pow_succ, mul_two]
      omega
  rw [hconst, List.sum_replicate, smul_eq_mul]
lemma champStart_succ (L:ℕ) (hL : 2 <= L) :
    champStart (L + 1) = champStart L + L * 2 ^ (L - 1) := by
  have h1 := flatMap_binDigits_length_block (L := L) (q := 2 ^ (L - 1)) hL le_rfl
  have h2 := flatMap_binDigits_length_pow (L + 1) (by omega)
  have hpow : 2 ^ (L + 1 - 1) = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k => simp [pow_succ, mul_two]
  rw [hpow] at h2
  rw [← h2, h1, mul_comm]
lemma champ_eq_of_mem_block {L idx : ℕ} (hL : 2 <= L)
    (hlo : champStart L <= idx) (hhi : idx < champStart (L + 1)) :
    let q := (idx - champStart L) / L
    let r := (idx - champStart L) % L
    champ idx = ((2 ^ (L - 1) + q) / 2 ^ (L - 1 - r)) % 2 := by
  intro q r
  have hLpos : 0 < L := by omega
  have hidx_eq : idx = champStart L + q * L + r := by
    have hdiv := Nat.div_add_mod (idx - champStart L) L
    rw [mul_comm] at hdiv
    dsimp [q, r]; omega
  have hr_lt : r < L := Nat.mod_lt _ hLpos
  have hq_lt : q < 2 ^ (L - 1) := by
    rw [champStart_succ L hL, mul_comm L] at hhi
    dsimp [q]
    rw [Nat.div_lt_iff_lt_mul hLpos]
    omega
  set m := 2 ^ (L - 1) + q
  have hm_lt_idx : m < idx + 1 := by
    have h2le : 2 ^ (L - 1) <= champStart L := by
      unfold champStart
      by_cases hL2 : L = 2
      · subst hL2; norm_num
      · have : 1 <= L - 2 := by omega
        nlinarith [Nat.one_le_two_pow (n := L - 1)]
    have hqle : q <= q * L := Nat.le_mul_of_pos_right q hLpos
    omega
  have hrange : List.range (idx + 1) =
      List.range m ++ [m] ++ (List.range (idx + 1 - (m + 1))).map (m + 1 + ·) := by
    have h1 : idx + 1 = (m + 1) + (idx + 1 - (m + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
  unfold champ
  rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  set pref := (List.range m).flatMap binDigits
  have hpref_len : pref.length = champStart L + q * L :=
    flatMap_binDigits_length_block hL (le_of_lt hq_lt)
  have hm_lo : 2 ^ (L - 1) <= m := Nat.le_add_right _ _
  have hm_hi : m < 2 ^ L := by
    have h2L : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      cases L with
      | zero => omega
      | succ k => simp [pow_succ, mul_two]
    omega
  have hbm_len : (binDigits m).length = L := binDigits_length_of_pow (by omega) hm_lo hm_hi
  have hget1 : ((pref ++ binDigits m) ++
      ((List.range (idx + 1 - (m + 1))).map (m + 1 + ·)).flatMap binDigits).getD idx 0 =
      (pref ++ binDigits m).getD idx 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_append, hpref_len, hbm_len]; omega)]
  rw [hget1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpref_len]
  have hsub : idx - (champStart L + q * L) = r := by omega
  rw [hsub, <- List.getD_eq_getElem?_getD]
  have hm_ne : m ≠ 0 := by
    have : 0 < 2 ^ (L - 1) := by positivity
    omega
  unfold binDigits
  rw [if_neg hm_ne]
  have hd_len : (Nat.digits 2 m).length = L := by
    have := hbm_len
    unfold binDigits at this
    rwa [if_neg hm_ne, List.length_reverse] at this
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hd_len]; omega)]
  rw [List.getElem_reverse]
  have hrev_idx : (Nat.digits 2 m).length - 1 - r = L - 1 - r := by omega
  have hgetD := Nat.getD_digits m (L - 1 - r) (b := 2) (by norm_num)
  rw [List.getD_eq_getElem _ _ (by omega)] at hgetD
  convert hgetD using 2
lemma champ_eq_of_mem_block_r_pos {L idx : ℕ} (hL : 2 <= L)
    (hlo : champStart L <= idx) (hhi : idx < champStart (L + 1))
    (hr : 1 <= (idx - champStart L) % L) :
    let q := (idx - champStart L) / L
    let r := (idx - champStart L) % L
    champ idx = (q / 2 ^ (L - 1 - r)) % 2 := by
  intro q r
  rw [champ_eq_of_mem_block hL hlo hhi]
  change ((2 ^ (L - 1) + q) / 2 ^ (L - 1 - r)) % 2 = (q / 2 ^ (L - 1 - r)) % 2
  have hr_lt : r < L := Nat.mod_lt _ (by omega)
  have hpow : 2 ^ (L - 1) = 2 ^ (L - 1 - r) * 2 ^ r := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, Nat.mul_add_div (by positivity)]
  have heven : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  rcases heven with ⟨t, ht⟩
  rw [ht, Nat.mul_add_mod]
lemma bit_eq_iff_fract (q j:ℕ) (b : Fin 2) :
    (q / 2 ^ j) % 2 = (b:ℕ) ↔
      Int.fract ((q:ℝ) / (2:ℝ) ^ (j + 1) - (b:ℝ) / 2) < 1 / 2 := by
  set a := q / 2 ^ (j + 1)
  set rem := q % 2 ^ (j + 1)
  have hrem_lt : rem < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
  have hq_eq : q = 2 ^ (j + 1) * a + rem := (Nat.div_add_mod q (2 ^ (j + 1))).symm
  have hbit : (q / 2 ^ j) % 2 = rem / 2 ^ j := by
    have h1 : 2 ^ (j + 1) * a = 2 ^ j * (2 * a) := by rw [pow_succ]; ring
    rw [hq_eq, h1, Nat.mul_add_div (by positivity), Nat.mul_add_mod]
    have hlt2 : rem / 2 ^ j < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hrem_lt; linarith
    exact Nat.mod_eq_of_lt hlt2
  have hdiv_real : (q:ℝ) / (2:ℝ) ^ (j + 1) = (a:ℝ) + (rem:ℝ) / (2:ℝ) ^ (j + 1) := by
    have hpos : (0:ℝ) < (2:ℝ) ^ (j + 1) := by positivity
    rw [hq_eq]; push_cast; field_simp [hpos.ne']
  have hrem_nonneg : (0:ℝ) <= (rem:ℝ) / (2:ℝ) ^ (j + 1) := by positivity
  have hrem_lt1 : (rem:ℝ) / (2:ℝ) ^ (j + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hrem_lt
  have hhalf_iff : rem / 2 ^ j = 0 ↔ (rem:ℝ) / (2:ℝ) ^ (j + 1) < 1 / 2 := by
    rw [Nat.div_eq_zero_iff_lt (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h2 : (2:ℝ) ^ (j + 1) = (2:ℝ) ^ j * 2 := pow_succ 2 j
    rw [h2]
    constructor
    · intro h
      have : (rem:ℝ) < (2:ℝ) ^ j := by exact_mod_cast h
      linarith
    · intro h
      have : (rem:ℝ) < (2:ℝ) ^ j := by linarith
      exact_mod_cast this
  rw [hbit, hdiv_real]
  fin_cases b
  · simp only [Nat.cast_zero, zero_div, sub_zero]
    rw [show (a:ℝ) + (rem:ℝ) / (2:ℝ) ^ (j + 1) =
        ((a:ℤ):ℝ) + (rem:ℝ) / (2:ℝ) ^ (j + 1) by norm_cast]
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hrem_nonneg, hrem_lt1⟩]
    exact hhalf_iff
  · simp only [Nat.cast_one]
    have hlt2 : rem / 2 ^ j < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hrem_lt; linarith
    have h1_iff : rem / 2 ^ j = 1 ↔ 1 / 2 <= (rem:ℝ) / (2:ℝ) ^ (j + 1) := by
      have : rem / 2 ^ j = 1 ↔ ¬ (rem / 2 ^ j = 0) := by omega
      rw [this, hhalf_iff, not_lt]
    rw [h1_iff]
    rw [show (a:ℝ) + (rem:ℝ) / (2:ℝ) ^ (j + 1) - 1 / 2 =
        ((a:ℤ):ℝ) + ((rem:ℝ) / (2:ℝ) ^ (j + 1) - 1 / 2) by norm_cast; ring]
    rw [Int.fract_intCast_add]
    by_cases hge : 1 / 2 <= (rem:ℝ) / (2:ℝ) ^ (j + 1)
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨fun _ => by linarith, fun _ => hge⟩
    · push Not at hge
      have hshift : (rem:ℝ) / (2:ℝ) ^ (j + 1) - 1 / 2 =
          ((-1:ℤ):ℝ) + ((rem:ℝ) / (2:ℝ) ^ (j + 1) + 1 / 2) := by push_cast; ring
      rw [hshift, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      constructor
      · intro h; linarith
      · intro h; linarith
lemma card_linear_congr_window {L c s M : ℕ} (hL : 1 <= L) (hc : 1 <= c) :
    ((range L).filter (fun a => (c * a + s) % L < M)).card <= (c + 1) * M := by
  set q0 := s / L
  set S := (range L).filter (fun a => (c * a + s) % L < M)
  have hsub : S ⊆ (Icc q0 (q0 + c)).biUnion (fun q =>
      S.filter (fun a => (c * a + s) / L = q)) := by
    intro a ha
    rw [mem_biUnion]
    have haL : a < L := (mem_range.mp (mem_filter.mp ha).1)
    refine ⟨(c * a + s) / L, ?_, mem_filter.mpr ⟨ha, rfl⟩⟩
    rw [mem_Icc]
    constructor
    · exact Nat.div_le_div_right (Nat.le_add_left s (c * a))
    · have h1 : c * a + s < c * L + s := by nlinarith
      have h2 : (c * a + s) / L <= (c * L + s) / L := Nat.div_le_div_right (le_of_lt h1)
      have h3 : (c * L + s) / L = c + s / L := by
        rw [mul_comm c L, Nat.mul_add_div hL]
      omega
  calc S.card <= ((Icc q0 (q0 + c)).biUnion (fun q =>
          S.filter (fun a => (c * a + s) / L = q))).card := card_le_card hsub
    _ <= ∑ q ∈ Icc q0 (q0 + c), (S.filter (fun a => (c * a + s) / L = q)).card :=
        card_biUnion_le
    _ <= ∑ _q ∈ Icc q0 (q0 + c), M := by
        apply sum_le_sum
        intro q _
        have hinj : Set.InjOn (fun a => (c * a + s) % L)
            (S.filter (fun a => (c * a + s) / L = q) : Set ℕ) := by
          intro a1 ha1 a2 ha2 heq
          simp only [mem_coe, mem_filter] at ha1 ha2
          have h1 := Nat.div_add_mod (c * a1 + s) L
          have h2 := Nat.div_add_mod (c * a2 + s) L
          dsimp only at heq
          rw [ha1.2, heq] at h1
          rw [ha2.2] at h2
          have : c * a1 + s = c * a2 + s := by linarith
          exact Nat.eq_of_mul_eq_mul_left hc (by omega)
        have hmap : ((S.filter (fun a => (c * a + s) / L = q)).image (fun a => (c * a + s) % L)) ⊆
            range M := by
          intro r hr
          rcases mem_image.mp hr with ⟨a, ha, rfl⟩
          exact mem_range.mpr (mem_filter.mp (mem_filter.mp ha).1).2
        calc (S.filter (fun a => (c * a + s) / L = q)).card
            = ((S.filter (fun a => (c * a + s) / L = q)).image (fun a => (c * a + s) % L)).card :=
              (card_image_of_injOn hinj).symm
          _ <= (range M).card := card_le_card hmap
          _ = M := card_range M
    _ = (c + 1) * M := by simp [Nat.card_Icc]; left; omega
lemma card_linear_congr_bad {L c s M₁ M₂ : ℕ} (hL : 1 <= L) (hc : 1 <= c) :
    ((range L).filter (fun a => (c * a + s) % L < M₁ ∨ L - M₂ <= (c * a + s) % L)).card ≤
      (c + 1) * (M₁ + M₂) := by
  have hsub : (range L).filter (fun a => (c * a + s) % L < M₁ ∨ L - M₂ <= (c * a + s) % L) ⊆
      (range L).filter (fun a => (c * a + (s + M₂)) % L < M₁ + M₂) := by
    intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    set r := (c * a + s) % L
    have hrL : r < L := Nat.mod_lt _ hL
    have hmod : (c * a + (s + M₂)) % L = (r + M₂) % L := by
      rw [show c * a + (s + M₂) = (c * a + s) + M₂ by ring, Nat.add_mod, Nat.add_mod r M₂, Nat.mod_mod]
    rw [hmod]
    rcases ha.2 with h1 | h2
    · by_cases hlt : r + M₂ < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have : (r + M₂) % L < L := Nat.mod_lt _ hL
        have hsub2 : r + M₂ - L < M₁ + M₂ := by omega
        by_cases hM2 : M₂ < L
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · omega
    · by_cases hM2 : M₂ < L
      · have hge : L <= r + M₂ := by omega
        have hlt2 : r + M₂ - L < M₂ := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (r + M₂) % L < L := Nat.mod_lt _ hL
        omega
  exact (card_le_card hsub).trans (card_linear_congr_window hL hc)
lemma card_bits_finset_eq {B : ℕ} (S : Finset ℕ) (hS : S ⊆ range B)
    (f : ℕ -> ℕ) (hf : ∀ j ∈ S, f j < 2) :
    ((range (2 ^ B)).filter (fun m => ∀ j ∈ S, (m / 2 ^ j) % 2 = f j)).card *
      2 ^ S.card = 2 ^ B := by
  induction B generalizing S f with
  | zero =>
    have hSe : S = ∅ := subset_empty.mp (by simpa using hS)
    subst hSe; simp
  | succ B ih =>
    set S' := (S.erase 0).image (· - 1)
    have hS'_sub : S' ⊆ range B := by
      intro j hj
      rcases mem_image.mp hj with ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      have hxB : x < B + 1 := mem_range.mp (hS (mem_erase.mp hx).2)
      exact mem_range.mpr (by omega)
    have hS'_card : S'.card = (S.erase 0).card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      have hy0 : y ≠ 0 := (mem_erase.mp hy).1
      dsimp only at hxy; omega
    set f' : ℕ -> ℕ := fun j => f (j + 1)
    have hf' : ∀ j ∈ S', f' j < 2 := by
      intro j hj
      rcases mem_image.mp hj with ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      have hxm : x ∈ S := (mem_erase.mp hx).2
      dsimp [f']; rw [Nat.sub_add_cancel (by omega)]
      exact hf x hxm
    have hih := ih S' hS'_sub f' hf'
    set A := (range (2 ^ B)).filter (fun q => ∀ j ∈ S', (q / 2 ^ j) % 2 = f' j)
    have hbit_succ : ∀ q b j, b < 2 -> ((2 * q + b) / 2 ^ (j + 1)) % 2 = (q / 2 ^ j) % 2 := by
      intro q b j hb
      rw [pow_succ', <- Nat.div_div_eq_div_mul]
      have : (2 * q + b) / 2 = q := by omega
      rw [this]
    have hbit_zero : ∀ q b, b < 2 -> ((2 * q + b) / 2 ^ 0) % 2 = b := by
      intro q b hb; simp; omega
    by_cases h0 : (0:ℕ) ∈ S
    ·
      have hcard_S : S.card = S'.card + 1 := by
        rw [hS'_card, card_erase_of_mem h0]
        have : 1 <= S.card := card_pos.mpr ⟨0, h0⟩
        omega
      have hbij : ((range (2 ^ (B + 1))).filter
          (fun m => ∀ j ∈ S, (m / 2 ^ j) % 2 = f j)).card = A.card := by
        apply card_bij (fun m _ => m / 2)
        · intro m hm
          rw [mem_filter] at hm ⊢
          refine ⟨mem_range.mpr ?_, ?_⟩
          · have : m < 2 ^ (B + 1) := mem_range.mp hm.1
            rw [pow_succ'] at this; omega
          · intro j hj
            rcases mem_image.mp hj with ⟨x, hx, rfl⟩
            have hx0 : x ≠ 0 := (mem_erase.mp hx).1
            have hxm : x ∈ S := (mem_erase.mp hx).2
            have hmx := hm.2 x hxm
            have hm_eq : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
            have h1 := hbit_succ (m / 2) (m % 2) (x - 1) (Nat.mod_lt _ (by norm_num))
            rw [← hm_eq, Nat.sub_add_cancel (by omega)] at h1
            dsimp [f']; rw [Nat.sub_add_cancel (by omega), <- h1, hmx]
        · intro m1 hm1 m2 hm2 hdiv
          have hb1 : m1 % 2 = f 0 := by
            have := (mem_filter.mp hm1).2 0 h0; simpa using this
          have hb2 : m2 % 2 = f 0 := by
            have := (mem_filter.mp hm2).2 0 h0; simpa using this
          omega
        · intro q hq
          rw [mem_filter] at hq
          refine ⟨2 * q + f 0, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
          · have hqB : q < 2 ^ B := mem_range.mp hq.1
            have hf0 : f 0 < 2 := hf 0 h0
            rw [pow_succ']; omega
          · intro j hj
            by_cases hj0 : j = 0
            · subst hj0; exact hbit_zero q (f 0) (hf 0 h0)
            · have hjm : j - 1 ∈ S' := mem_image.mpr ⟨j, mem_erase.mpr ⟨hj0, hj⟩, rfl⟩
              have hq' := hq.2 (j - 1) hjm
              have h1 := hbit_succ q (f 0) (j - 1) (hf 0 h0)
              rw [Nat.sub_add_cancel (by omega)] at h1
              dsimp [f'] at hq'
              rw [Nat.sub_add_cancel (by omega)] at hq'
              rw [h1, hq']
          · have hf0 : f 0 < 2 := hf 0 h0; omega
      rw [hbij, hcard_S, pow_succ, <- mul_assoc, hih, pow_succ]
    ·
      have hcard_S : S.card = S'.card := by
        rw [hS'_card, erase_eq_of_notMem h0]
      have hbij : ((range (2 ^ (B + 1))).filter
          (fun m => ∀ j ∈ S, (m / 2 ^ j) % 2 = f j)).card = (A ×ˢ range 2).card := by
        apply card_bij (fun m _ => (m / 2, m % 2))
        · intro m hm
          rw [mem_filter] at hm
          rw [mem_product, mem_filter, mem_range, mem_range]
          refine ⟨⟨?_, ?_⟩, Nat.mod_lt _ (by norm_num)⟩
          · have : m < 2 ^ (B + 1) := mem_range.mp hm.1
            rw [pow_succ'] at this; omega
          · intro j hj
            rcases mem_image.mp hj with ⟨x, hx, rfl⟩
            have hx0 : x ≠ 0 := (mem_erase.mp hx).1
            have hxm : x ∈ S := (mem_erase.mp hx).2
            have hmx := hm.2 x hxm
            have hm_eq : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
            have h1 := hbit_succ (m / 2) (m % 2) (x - 1) (Nat.mod_lt _ (by norm_num))
            rw [← hm_eq, Nat.sub_add_cancel (by omega)] at h1
            dsimp [f']; rw [Nat.sub_add_cancel (by omega), <- h1, hmx]
        · intro m1 _ m2 _ heq
          have h1 := Prod.mk.inj heq
          omega
        · rintro ⟨q, b⟩ hqb
          rw [mem_product, mem_filter, mem_range, mem_range] at hqb
          refine ⟨2 * q + b, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
          · rw [pow_succ']; omega
          · intro j hj
            have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
            have hjm : j - 1 ∈ S' := mem_image.mpr ⟨j, mem_erase.mpr ⟨hj0, hj⟩, rfl⟩
            have hq' := hqb.1.2 (j - 1) hjm
            have h1 := hbit_succ q b (j - 1) hqb.2
            rw [Nat.sub_add_cancel (by omega)] at h1
            dsimp [f'] at hq'
            rw [Nat.sub_add_cancel (by omega)] at hq'
            rw [h1, hq']
          · ext <;> dsimp <;> omega
      rw [hbij, card_product, card_range, hcard_S]
      calc A.card * 2 * 2 ^ S'.card = (A.card * 2 ^ S'.card) * 2 := by ring
        _ = 2 ^ B * 2 := by rw [hih]
        _ = 2 ^ (B + 1) := by rw [pow_succ]
lemma card_bits_eq_two_pow_clean {B k : ℕ} (idx : Fin k -> ℕ) (hinj : Function.Injective idx)
    (hlt : ∀ u, idx u < B) (w : Fin k -> Fin 2) :
    ((range (2 ^ B)).filter (fun m => ∀ u : Fin k, (m / 2 ^ (idx u)) % 2 = (w u:ℕ))).card *
      2 ^ k = 2 ^ B := by
  classical
  set S := univ.image idx
  have hScard : S.card = k := by
    rw [card_image_of_injective _ hinj, card_fin]
  have hSsub : S ⊆ range B := by
    intro j hj
    rcases mem_image.mp hj with ⟨u, _, rfl⟩
    exact mem_range.mpr (hlt u)
  let f : ℕ -> ℕ := fun j => if h : ∃ u, idx u = j then (w h.choose:ℕ) else 0
  have hf : ∀ j ∈ S, f j < 2 := by
    intro j hj
    dsimp [f]
    split_ifs with h
    · exact (w h.choose).isLt
    · norm_num
  have hfilt : (range (2 ^ B)).filter (fun m => ∀ u : Fin k, (m / 2 ^ (idx u)) % 2 = (w u:ℕ)) =
      (range (2 ^ B)).filter (fun m => ∀ j ∈ S, (m / 2 ^ j) % 2 = f j) := by
    ext m
    simp only [mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hm j hj
      rcases mem_image.mp hj with ⟨u, _, rfl⟩
      have hex : ∃ v, idx v = idx u := ⟨u, rfl⟩
      dsimp [f]; rw [dif_pos hex]
      have heq : hex.choose = u := hinj hex.choose_spec
      rw [heq]; exact hm u
    · intro hm u
      have huS : idx u ∈ S := mem_image.mpr ⟨u, mem_univ u, rfl⟩
      have hmu := hm (idx u) huS
      have hex : ∃ v, idx v = idx u := ⟨u, rfl⟩
      dsimp [f] at hmu; rw [dif_pos hex] at hmu
      have heq : hex.choose = u := hinj hex.choose_spec
      rwa [heq] at hmu
  rw [hfilt, <- hScard]
  exact card_bits_finset_eq S hSsub f hf
lemma card_bits_arith_prog_approx {T q0 c e c' B k : ℕ} (hc_eq : c = 2 ^ e * c') (hodd : Odd c')
    (idx : Fin k -> ℕ) (hinj : Function.Injective idx)
    (hge : ∀ u, e <= idx u) (hlt : ∀ u, idx u < B) (w : Fin k -> Fin 2) :
    |(((range T).filter
        (fun t => ∀ u : Fin k, ((q0 + c * t) / 2 ^ (idx u)) % 2 = (w u:ℕ))).card:ℝ) -
        (T:ℝ) / (2:ℝ) ^ k| <= (2:ℝ) ^ (B - e) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have heB : e <= B := by
    have hu : 0 < k := by omega
    exact le_of_lt (lt_of_le_of_lt (hge ⟨0, hu⟩) (hlt ⟨0, hu⟩))
  set B' := B - e
  set P := 2 ^ B'
  have hPpos : 0 < P := by positivity
  set idx' : Fin k -> ℕ := fun u => idx u - e
  have hinj' : Function.Injective idx' := by
    intro u v huv
    apply hinj
    have hu := hge u; have hv := hge v
    dsimp [idx'] at huv; omega
  have hlt' : ∀ u, idx' u < B' := by
    intro u; have hu := hge u; have hlu := hlt u; dsimp [idx', B']; omega
  set q0' := q0 / 2 ^ e
  have hbit_red : ∀ t u, ((q0 + c * t) / 2 ^ (idx u)) % 2 =
      (((q0' + c' * t) % P) / 2 ^ (idx' u)) % 2 := by
    intro t u
    have hpow : 2 ^ (idx u) = 2 ^ e * 2 ^ (idx' u) := by
      rw [← pow_add]; congr 1; have := hge u; dsimp [idx']; omega
    rw [hpow, <- Nat.div_div_eq_div_mul]
    have hdiv_e : (q0 + c * t) / 2 ^ e = q0' + c' * t := by
      rw [hc_eq, mul_assoc, add_comm, Nat.mul_add_div (by positivity), add_comm]
    rw [hdiv_e]
    have hmod_div : ∀ n, (n / 2 ^ (idx' u)) % 2 = ((n % P) / 2 ^ (idx' u)) % 2 := by
      intro n
      have hP_eq : P = 2 ^ (idx' u + 1) * 2 ^ (B' - (idx' u + 1)) := by
        dsimp [P]; rw [← pow_add]; congr 1; have := hlt' u; omega
      have h1 : n = 2 ^ (idx' u) * (2 * (2 ^ (B' - (idx' u + 1)) * (n / P))) + n % P := by
        have hdm := Nat.div_add_mod n P
        have h2 : P * (n / P) = 2 ^ (idx' u) * (2 * (2 ^ (B' - (idx' u + 1)) * (n / P))) := by
          calc P * (n / P) = (2 ^ (idx' u + 1) * 2 ^ (B' - (idx' u + 1))) * (n / P) := congrArg (· * (n / P)) hP_eq
            _ = _ := by rw [pow_succ]; ring
        linarith
      conv_lhs => rw [h1]
      rw [Nat.mul_add_div (by positivity), Nat.mul_add_mod]
    exact hmod_div (q0' + c' * t)
  have hcop : Nat.Coprime c' P :=
    Nat.Coprime.pow_right B' (Nat.coprime_two_right.mpr hodd)
  have hblock : ∀ b : ℕ,
      (((Ico (b * P) ((b + 1) * P)).filter
        (fun t => ∀ u : Fin k, ((q0 + c * t) / 2 ^ (idx u)) % 2 = (w u:ℕ))).card:ℝ) =
        (P:ℝ) / (2:ℝ) ^ k := by
    intro b
    have hbij : ((Ico (b * P) ((b + 1) * P)).filter
        (fun t => ∀ u : Fin k, ((q0 + c * t) / 2 ^ (idx u)) % 2 = (w u:ℕ))).card =
        ((range P).filter (fun m => ∀ u : Fin k, (m / 2 ^ (idx' u)) % 2 = (w u:ℕ))).card := by
      apply card_bij (fun t _ => (q0' + c' * t) % P)
      · intro t ht
        rw [mem_filter] at ht ⊢
        refine ⟨mem_range.mpr (Nat.mod_lt _ hPpos), fun u => ?_⟩
        rw [← hbit_red t u]; exact ht.2 u
      · intro t1 ht1 t2 ht2 heq
        have ht1' := mem_Ico.mp (mem_filter.mp ht1).1
        have ht2' := mem_Ico.mp (mem_filter.mp ht2).1
        have hmod : (c' * t1:ℕ) ≡ c' * t2 [MOD P] := by
          have hadd : q0' + c' * t1 ≡ q0' + c' * t2 [MOD P] := heq
          exact Nat.ModEq.add_left_cancel' q0' hadd
        have htmod : t1 ≡ t2 [MOD P] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
        have h1 : t1 = b * P + (t1 - b * P) := by omega
        have h2 : t2 = b * P + (t2 - b * P) := by omega
        have hr1 : t1 - b * P < P := by nlinarith
        have hr2 : t2 - b * P < P := by nlinarith
        have h3 : t1 - b * P ≡ t2 - b * P [MOD P] := by
          have : b * P + (t1 - b * P) ≡ b * P + (t2 - b * P) [MOD P] := by rwa [← h1, <- h2]
          exact Nat.ModEq.add_left_cancel' (b * P) this
        change (t1 - b * P) % P = (t2 - b * P) % P at h3
        rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h3
        omega
      · intro m hm
        rw [mem_filter] at hm
        have : NeZero P := ⟨hPpos.ne'⟩
        let u_unit : (ZMod P)ˣ := ZMod.unitOfCoprime c' hcop
        let s_z : ZMod P := (u_unit⁻¹ : (ZMod P)ˣ) * ((m : ZMod P) - (q0' : ZMod P))
        let s:ℕ:=s_z.val
        have hs_lt : s < P := ZMod.val_lt s_z
        have hmod_eq : (q0' + c' * (b * P + s)) % P = m := by
          have hz : ((q0' + c' * (b * P + s):ℕ) : ZMod P) = (m : ZMod P) := by
            push_cast
            rw [ZMod.natCast_self P, mul_zero, zero_add, ZMod.natCast_zmod_val s_z]
            have hu_val : (u_unit : ZMod P) = (c' : ZMod P) := ZMod.coe_unitOfCoprime c' hcop
            dsimp [s_z]; rw [← hu_val, <- mul_assoc, Units.mul_inv, one_mul]; ring
          rw [← ZMod.val_natCast (n := P), hz, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hm.1)]
        refine ⟨b * P + s, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by nlinarith⟩, fun u => ?_⟩, hmod_eq⟩
        rw [hbit_red (b * P + s) u, hmod_eq]; exact hm.2 u
    rw [hbij]
    have hcnt := card_bits_eq_two_pow_clean idx' hinj' hlt' w
    have hcnt_r : ((((range P).filter
        (fun m => ∀ u : Fin k, (m / 2 ^ (idx' u)) % 2 = (w u:ℕ))).card:ℝ) * (2:ℝ) ^ k) =
        (P:ℝ) := by exact_mod_cast hcnt
    rw [eq_div_iff (by positivity)]
    exact hcnt_r
  set Q := T / P
  set R := T % P
  have hTR : Q * P + R = T := by rw [mul_comm]; exact Nat.div_add_mod T P
  have hR_lt : R < P := Nat.mod_lt _ hPpos
  set Pred : ℕ -> Prop := fun t => ∀ u : Fin k, ((q0 + c * t) / 2 ^ (idx u)) % 2 = (w u:ℕ)
  have hsplit : ((range T).filter Pred).card =
      (∑ b ∈ range Q, ((Ico (b * P) ((b + 1) * P)).filter Pred).card) +
      ((Ico (Q * P) T).filter Pred).card := by
    have hunion : range T =
        ((range Q).biUnion (fun b => Ico (b * P) ((b + 1) * P))) ∪
        Ico (Q * P) T := by
      ext t
      simp only [mem_range, mem_union, mem_biUnion, mem_Ico]
      constructor
      · intro ht
        by_cases hlt : t < Q * P
        · left
          refine ⟨t / P, ?_, Nat.div_mul_le_self t P, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul hPpos).mpr (by linarith)
          · have := Nat.lt_div_mul_add (a := t) hPpos; linarith
        · right; omega
      · rintro (⟨b, hb, _, ht⟩ | ⟨_, ht⟩)
        · have : (b + 1) * P <= Q * P := Nat.mul_le_mul_right P hb
          omega
        · exact ht
    rw [hunion, filter_union, card_union_of_disjoint, filter_biUnion,
      card_biUnion]
    · intro b1 _ b2 _ hne
      dsimp [Function.onFun]
      rw [disjoint_left]
      intro t ht1 ht2
      have h1 := mem_Ico.mp (mem_filter.mp ht1).1
      have h2 := mem_Ico.mp (mem_filter.mp ht2).1
      have : b1 < b2 ∨ b2 < b1 := lt_or_gt_of_ne hne
      rcases this with h | h
      · have : (b1 + 1) * P <= b2 * P := Nat.mul_le_mul_right P h
        omega
      · have : (b2 + 1) * P <= b1 * P := Nat.mul_le_mul_right P h
        omega
    · rw [disjoint_left]
      intro t ht1 ht2
      have h1 := (mem_filter.mp ht1).1
      have h2 := mem_Ico.mp (mem_filter.mp ht2).1
      rcases mem_biUnion.mp h1 with ⟨b, hb, hbt⟩
      have hb' := mem_range.mp hb
      have hbt' := mem_Ico.mp hbt
      have : (b + 1) * P <= Q * P := Nat.mul_le_mul_right P hb'
      omega
  have hcast : (((range T).filter Pred).card:ℝ) =
      (Q:ℝ) * ((P:ℝ) / (2:ℝ) ^ k) + (((Ico (Q * P) T).filter Pred).card:ℝ) := by
    rw [hsplit]
    push_cast
    congr 1
    rw [sum_congr rfl (fun b _ => hblock b)]
    simp
  have hrem_le : (((Ico (Q * P) T).filter Pred).card:ℝ) <= (R:ℝ) := by
    have h1 : ((Ico (Q * P) T).filter Pred).card <= (Ico (Q * P) T).card :=
      card_filter_le _ _
    rw [Nat.card_Ico] at h1
    have h2 : T - Q * P = R := by omega
    rw [h2] at h1
    exact_mod_cast h1
  have hTR_r : (T:ℝ) = (Q:ℝ) * (P:ℝ) + (R:ℝ) := by exact_mod_cast hTR.symm
  have hdiff : (((range T).filter Pred).card:ℝ) - (T:ℝ) / (2:ℝ) ^ k =
      (((Ico (Q * P) T).filter Pred).card:ℝ) - (R:ℝ) / (2:ℝ) ^ k := by
    rw [hcast, hTR_r]; ring
  rw [hdiff, abs_le]
  have hR_le_P : (R:ℝ) <= (2:ℝ) ^ (B - e) := by exact_mod_cast le_of_lt hR_lt
  have h2k_ge1 : (1:ℝ) <= (2:ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
  have hR_div_le : (R:ℝ) / (2:ℝ) ^ k <= (R:ℝ) := div_le_self (Nat.cast_nonneg R) h2k_ge1
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (((Ico (Q * P) T).filter Pred).card)]
  · linarith [div_nonneg (Nat.cast_nonneg R) (by positivity : (0:ℝ) <= (2:ℝ) ^ k)]
noncomputable def eChar (x:ℝ):ℂ:=Complex.exp (2 * Real.pi * Complex.I * x)
lemma norm_eChar (x:ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have : (2 * Real.pi * Complex.I * (x:ℂ)) = ((2 * Real.pi * x:ℝ):ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
lemma eChar_zero : eChar 0 = 1 := by simp [eChar]
lemma eChar_add (x y:ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma eChar_sub (x y:ℝ) : eChar (x - y) = eChar x * star (eChar y) := by
  unfold eChar
  have hstar : star (Complex.exp (2 * Real.pi * Complex.I * (y:ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (y:ℂ))) := by
    rw [Complex.star_def, <- Complex.exp_conj]
    congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hstar, <- Complex.exp_add]; congr 1; push_cast; ring
lemma eChar_int (k:ℤ) : eChar (k:ℝ) = 1 := by
  unfold eChar
  have : (2 * Real.pi * Complex.I * ((k:ℝ):ℂ)) = (k:ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
lemma eChar_nat_mul (n:ℕ) (x:ℝ) : eChar ((n:ℝ) * x) = (eChar x) ^ n := by
  induction n with
  | zero => simp [eChar]
  | succ n ih =>
    push_cast; rw [add_mul, one_mul, eChar_add, ih, pow_succ]
noncomputable def distToInt (x:ℝ):ℝ:=min (Int.fract x) (1 - Int.fract x)
lemma distToInt_nonneg (x:ℝ) : 0 <= distToInt x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
lemma distToInt_le_half (x:ℝ) : distToInt x <= 1 / 2 := by
  unfold distToInt
  by_cases h : Int.fract x <= 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)
lemma distToInt_add_int (x:ℝ) (k:ℤ) : distToInt (x + k) = distToInt x := by
  unfold distToInt; rw [Int.fract_add_intCast]
lemma distToInt_neg (x:ℝ) : distToInt (-x) = distToInt x := by
  unfold distToInt
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, min_comm]; congr 1; ring
noncomputable def weylTerm (M:ℝ) (x:ℝ) : ℝ :=
  if distToInt x = 0 then M else min M (1 / (2 * distToInt x))
lemma weylTerm_nonneg {M : ℝ} (hM : 0 <= M) (x:ℝ) : 0 <= weylTerm M x := by
  unfold weylTerm
  split_ifs with h
  · exact hM
  · exact le_min hM (div_nonneg zero_le_one (by linarith [distToInt_nonneg x]))
lemma weylTerm_mono {M₁ M₂ : ℝ} (h : M₁ <= M₂) (x:ℝ) : weylTerm M₁ x <= weylTerm M₂ x := by
  unfold weylTerm
  split_ifs with h0
  · exact h
  · exact min_le_min_right _ h
lemma norm_one_sub_eChar (x:ℝ) : 4 * distToInt x <= ‖1 - eChar x‖ := by
  set θ := distToInt x
  have hθ0 : 0 <= θ := distToInt_nonneg x
  have hθh : θ <= 1 / 2 := distToInt_le_half x
  have hnorm : ‖1 - eChar x‖ = 2 * |sin (Real.pi * x)| := by
    have h1 : (1:ℂ) - eChar x =
        eChar (x / 2) * (eChar (-(x / 2)) - eChar (x / 2)) := by
      rw [mul_sub, <- eChar_add, <- eChar_add]
      have h0 : x / 2 + -(x / 2) = 0 := by ring
      have hx : x / 2 + x / 2 = x := by ring
      rw [h0, hx, eChar_zero]
    rw [h1, norm_mul, norm_eChar, one_mul]
    have hsin : eChar (-(x / 2)) - eChar (x / 2) = -2 * Complex.I * Complex.sin (Real.pi * x) := by
      rw [Complex.sin]
      unfold eChar
      have hA : 2 * Real.pi * Complex.I * (-(x / 2):ℝ) = -(Real.pi * (x:ℂ) * Complex.I) := by push_cast; ring
      have hB : 2 * Real.pi * Complex.I * ((x / 2):ℝ) = Real.pi * (x:ℂ) * Complex.I := by push_cast; ring
      rw [hA, hB, show (-(Real.pi * (x:ℂ))) * Complex.I = -(Real.pi * (x:ℂ) * Complex.I) by ring]
      field_simp [Complex.I_ne_zero]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (Complex.exp (-(Real.pi * (x:ℂ) * Complex.I)) - Complex.exp (Real.pi * (x:ℂ) * Complex.I)) * hI2
    rw [hsin, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [show (Real.pi:ℂ) * (x:ℂ) = ((Real.pi * x:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hsin_eq : |sin (Real.pi * x)| = sin (Real.pi * θ) := by
    have hx : x = (⌊x⌋:ℝ) + Int.fract x := (Int.floor_add_fract x).symm
    have hper : |sin (Real.pi * x)| = |sin (Real.pi * Int.fract x)| := by
      conv_lhs => rw [hx, mul_add, mul_comm Real.pi (⌊x⌋:ℝ)]
      rw [Real.sin_add, Real.sin_int_mul_pi, zero_mul, zero_add, Real.cos_int_mul_pi,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [hper]
    have hf0 : 0 <= Int.fract x := Int.fract_nonneg x
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    have hsin_nn : 0 <= sin (Real.pi * Int.fract x) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_nn]
    dsimp [θ, distToInt]
    by_cases h : Int.fract x <= 1 / 2
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), mul_sub, mul_one, sin_pi_sub]
  rw [hsin_eq]
  have hml := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith [Real.pi_pos])
  have hsimp : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
  linarith
lemma geom_sum_eChar_le (M:ℕ) (β γ:ℝ) :
    ‖∑ t ∈ range M, eChar (β * (t:ℝ) + γ)‖ <= weylTerm (M:ℝ) β := by
  have htriv : ‖∑ t ∈ range M, eChar (β * (t:ℝ) + γ)‖ <= (M:ℝ) := by
    calc ‖∑ t ∈ range M, eChar (β * (t:ℝ) + γ)‖
       <= ∑ t ∈ range M, ‖eChar (β * (t:ℝ) + γ)‖ := norm_sum_le _ _
      _ = (M:ℝ) := by simp [norm_eChar]
  unfold weylTerm
  split_ifs with h0
  · exact htriv
  · apply le_min htriv
    have hpos : 0 < distToInt β := lt_of_le_of_ne (distToInt_nonneg β) (Ne.symm h0)
    have hden_ge : 4 * distToInt β <= ‖1 - eChar β‖ := norm_one_sub_eChar β
    have hne : eChar β ≠ 1 := by
      intro heq
      rw [heq, sub_self, norm_zero] at hden_ge
      linarith
    have hsum : ∑ t ∈ range M, eChar (β * (t:ℝ) + γ) =
        eChar γ * ∑ t ∈ range M, (eChar β) ^ t := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [eChar_add, mul_comm (eChar γ), mul_comm β (t:ℝ), eChar_nat_mul]
    rw [hsum, norm_mul, norm_eChar, one_mul, geom_sum_eq hne]
    rw [norm_div, norm_sub_rev (eChar β ^ M) 1, norm_sub_rev (eChar β) 1]
    have hnum : ‖(1:ℂ) - eChar β ^ M‖ <= 2 := by
      calc ‖(1:ℂ) - eChar β ^ M‖ <= ‖(1:ℂ)‖ + ‖eChar β ^ M‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, norm_eChar, one_pow]; norm_num
    have hden_pos : 0 < ‖(1:ℂ) - eChar β‖ := lt_of_lt_of_le (by linarith) hden_ge
    calc ‖(1:ℂ) - eChar β ^ M‖ / ‖(1:ℂ) - eChar β‖
       <= 2 / (4 * distToInt β) := div_le_div₀ (by norm_num) hnum (by linarith) hden_ge
      _ = 1 / (2 * distToInt β) := by field_simp [hpos.ne']; ring
lemma card_divisors_le (ν:ℝ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 <= m -> ((Nat.divisors m).card:ℝ) <= C * (m:ℝ) ^ ν := by
  set c0:ℝ:=min 1 (ν * log 2)
  have hc0_pos : 0 < c0 := lt_min zero_lt_one (mul_pos hν (log_pos (by norm_num)))
  have hc0_le1 : c0 <= 1 := min_le_left _ _
  set c:ℝ:=c0⁻¹
  have hc_ge1 : 1 <= c := (one_le_inv₀ hc0_pos).mpr hc0_le1
  set P0:ℕ:=Nat.ceil ((2:ℝ) ^ (1 / ν)) + 1
  refine ⟨c ^ P0, by positivity, ?_⟩
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [Nat.card_divisors hm0, Nat.cast_prod]
  have hm_prod : (m:ℝ) ^ ν = ∏ p ∈ m.primeFactors, ((p:ℝ) ^ ν) ^ (m.factorization p) := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    conv_lhs => rw [hfac, Nat.cast_prod]
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    apply prod_congr rfl
    intro p _
    rw [Nat.cast_pow, <- rpow_natCast (p:ℝ), <- rpow_mul (Nat.cast_nonneg p),
     <- rpow_natCast ((p:ℝ) ^ ν), <- rpow_mul (Nat.cast_nonneg p), mul_comm]
  rw [hm_prod]
  have hfactor_le : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1:ℕ):ℝ) ≤
        (if p < P0 then c else 1) * ((p:ℝ) ^ ν) ^ (m.factorization p) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) <= (p:ℝ) := by exact_mod_cast hp_prime.two_le
    set a := m.factorization p
    split_ifs with hlt
    ·
      have h2_le_p : (2:ℝ) ^ (ν * (a:ℝ)) <= ((p:ℝ) ^ ν) ^ a := by
        rw [← rpow_natCast ((p:ℝ) ^ ν), <- rpow_mul (by linarith)]
        exact rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hexp : (a:ℝ) + 1 <= c * (2:ℝ) ^ (ν * (a:ℝ)) := by
        have h1 : (2:ℝ) ^ (ν * (a:ℝ)) = Real.exp ((ν * log 2) * (a:ℝ)) := by
          rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
          congr 1; ring
        rw [h1]
        have h2 : (ν * log 2) * (a:ℝ) + 1 <= Real.exp ((ν * log 2) * (a:ℝ)) :=
          Real.add_one_le_exp _
        have h3 : c0 * ((a:ℝ) + 1) <= (ν * log 2) * (a:ℝ) + 1 := by
          have hc0_le2 : c0 <= ν * log 2 := min_le_right _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) a]
        have h4 : c0 * ((a:ℝ) + 1) <= Real.exp ((ν * log 2) * (a:ℝ)) := le_trans h3 h2
        rw [show c = c0⁻¹ from rfl, <- div_eq_inv_mul, le_div_iff₀ hc0_pos]
        linarith
      push_cast
      exact le_trans hexp (mul_le_mul_of_nonneg_left h2_le_p (by positivity))
    ·
      rw [one_mul]
      have hp_ge : (2:ℝ) ^ (1 / ν) <= (p:ℝ) := by
        have hP0 : P0 <= p := by omega
        have h1 : (2:ℝ) ^ (1 / ν) <= (Nat.ceil ((2:ℝ) ^ (1 / ν)):ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ((2:ℝ) ^ (1 / ν)):ℝ) <= (p:ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2:ℝ) ^ (1 / ν)) <= p)
        exact le_trans h1 h2
      have hpv : (2:ℝ) <= (p:ℝ) ^ ν := by
        calc (2:ℝ) = ((2:ℝ) ^ (1 / ν)) ^ ν := by
              rw [← rpow_mul (by norm_num)]; field_simp [hν.ne']; simp
          _ <= (p:ℝ) ^ ν := rpow_le_rpow (by positivity) hp_ge hν.le
      have h2a : ((a + 1:ℕ):ℝ) <= (2:ℝ) ^ a := by
        exact_mod_cast (Nat.lt_two_pow_self (n := a) : a < 2 ^ a)
      exact le_trans h2a (pow_le_pow_left₀ (by norm_num) hpv a)
  calc ∏ p ∈ m.primeFactors, ((m.factorization p + 1:ℕ):ℝ)
     <= ∏ p ∈ m.primeFactors, ((if p < P0 then c else 1) * ((p:ℝ) ^ ν) ^ (m.factorization p)) :=
        prod_le_prod (fun p _ => by positivity) hfactor_le
    _ = (∏ p ∈ m.primeFactors, (if p < P0 then c else 1)) *
          (∏ p ∈ m.primeFactors, ((p:ℝ) ^ ν) ^ (m.factorization p)) := prod_mul_distrib
    _ <= c ^ P0 * (∏ p ∈ m.primeFactors, ((p:ℝ) ^ ν) ^ (m.factorization p)) := by
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun p _ => by positivity))
        have h1 : ∏ p ∈ m.primeFactors, (if p < P0 then c else 1) =
            ∏ p ∈ m.primeFactors.filter (· < P0), c := by
          rw [← prod_filter]
        rw [h1, prod_const]
        have hcard : (m.primeFactors.filter (· < P0)).card <= P0 := by
          calc (m.primeFactors.filter (· < P0)).card
             <= (range P0).card := card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
            _ = P0 := card_range P0
        exact pow_le_pow_right₀ hc_ge1 hcard
lemma weyl_square_step {T M : ℕ} (hMT : M <= T) (f : ℕ -> ℝ) :
    ‖∑ t ∈ range M, eChar (f t)‖ ^ 2 ≤
      (T:ℝ) + 2 * ∑ h ∈ Icc 1 (T - 1),
        ‖∑ t ∈ range (M - h), eChar (f (t + h) - f t)‖ := by
  set S := ∑ t ∈ range M, eChar (f t)
  have hsq : (‖S‖ ^ 2:ℝ) = (S * star S).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hexpand : S * star S =
      ∑ t1 ∈ range M, ∑ t2 ∈ range M, eChar (f t1 - f t2) := by
    rw [show S = ∑ t ∈ range M, eChar (f t) from rfl, star_sum, sum_mul]
    apply sum_congr rfl
    intro t1 _
    rw [mul_sum]
    apply sum_congr rfl
    intro t2 _
    exact (eChar_sub (f t1) (f t2)).symm
  have hpair : ∑ t1 ∈ range M, ∑ t2 ∈ range M, eChar (f t1 - f t2) =
      (M:ℂ) +
      (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), eChar (f (t + h) - f t)) +
      (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), star (eChar (f (t + h) - f t))) := by
    rw [← sum_product']
    set P := range M ×ˢ range M
    set D := P.filter (fun p => p.1 = p.2)
    set U := P.filter (fun p => p.2 < p.1)
    set L := P.filter (fun p => p.1 < p.2)
    have hP : P = D ∪ U ∪ L := by
      ext ⟨a, b⟩
      simp only [P, D, U, L, mem_union, mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy a b with hab | hab | hab
        · exact Or.inr ⟨h, hab⟩
        · exact Or.inl (Or.inl ⟨h, hab⟩)
        · exact Or.inl (Or.inr ⟨h, hab⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hDU : Disjoint D U := disjoint_left.mpr (fun p h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)
    have hDUL : Disjoint (D ∪ U) L := disjoint_left.mpr (fun p h1 h2 => by
      have hL := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hD | hU
      · have := (mem_filter.mp hD).2; omega
      · have := (mem_filter.mp hU).2; omega)
    rw [hP, sum_union hDUL, sum_union hDU]
    congr 1; congr 1
    ·
      have hD_sum : ∑ x ∈ D, eChar (f x.1 - f x.2) = ∑ _x ∈ D, (1:ℂ) := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2, sub_self, eChar_zero]
      rw [hD_sum, sum_const, nsmul_eq_mul, mul_one]
      have hD_card : D.card = M := by
        have : D = (range M).image (fun t => (t, t)) := by
          ext ⟨a, b⟩
          simp only [D, P, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, h⟩ => ⟨a, ha, rfl, h⟩, fun ⟨t, ht, h1, h2⟩ => ⟨⟨h1 ▸ ht, h2 ▸ ht⟩, h1 ▸ h2 ▸ rfl⟩⟩
        rw [this, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_range]
      rw [hD_card]
    ·
      rw [sum_sigma']
      refine sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [U, P, mem_filter, mem_product, mem_range] at hp
        simp only [mem_sigma, mem_Icc, mem_range]; omega
      · intro p1 hp1 p2 hp2 heq
        simp only [U, P, mem_filter, mem_product, mem_range] at hp1 hp2
        have h1 : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Sigma.fst heq
        have h2 : p1.2 = p2.2 := by
          have := Sigma.mk.inj_iff.mp heq
          exact eq_of_heq this.2
        ext <;> omega
      · rintro ⟨h, t⟩ hht
        simp only [mem_sigma, mem_Icc, mem_range] at hht
        refine ⟨(t + h, t), ?_, ?_⟩
        · simp only [U, P, mem_filter, mem_product, mem_range]; omega
        · ext <;> simp
      · intro p hp
        simp only [U, P, mem_filter, mem_product, mem_range] at hp
        have : p.2 + (p.1 - p.2) = p.1 := by omega
        rw [this]
    ·
      rw [sum_sigma']
      refine sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [L, P, mem_filter, mem_product, mem_range] at hp
        simp only [mem_sigma, mem_Icc, mem_range]; omega
      · intro p1 hp1 p2 hp2 heq
        simp only [L, P, mem_filter, mem_product, mem_range] at hp1 hp2
        have h1 : p1.2 - p1.1 = p2.2 - p2.1 := congrArg Sigma.fst heq
        have h2 : p1.1 = p2.1 := by
          have := Sigma.mk.inj_iff.mp heq
          exact eq_of_heq this.2
        ext <;> omega
      · rintro ⟨h, t⟩ hht
        simp only [mem_sigma, mem_Icc, mem_range] at hht
        refine ⟨(t, t + h), ?_, ?_⟩
        · simp only [L, P, mem_filter, mem_product, mem_range]; omega
        · ext <;> simp
      · intro p hp
        simp only [L, P, mem_filter, mem_product, mem_range] at hp
        have hsub : f p.1 - f p.2 = -(f (p.1 + (p.2 - p.1)) - f p.1) := by
          have : p.1 + (p.2 - p.1) = p.2 := by omega
          rw [this]; ring
        rw [hsub]
        have hneg : ∀ y, eChar (-y) = star (eChar y) := fun y => by
          simpa [eChar_zero] using eChar_sub 0 y
        exact hneg _
  rw [hsq, hexpand, hpair]
  have hre : ((M:ℂ) +
      (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), eChar (f (t + h) - f t)) +
      (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), star (eChar (f (t + h) - f t)))).re =
      (M:ℝ) + 2 * (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), eChar (f (t + h) - f t)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.re_sum, Complex.star_def, Complex.conj_re]
    ring
  rw [hre]
  have hMT_r : (M:ℝ) <= (T:ℝ) := by exact_mod_cast hMT
  have hsum_le : (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), eChar (f (t + h) - f t)).re ≤
      ∑ h ∈ Icc 1 (T - 1), ‖∑ t ∈ range (M - h), eChar (f (t + h) - f t)‖ := by
    calc (∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), eChar (f (t + h) - f t)).re
       <= ‖∑ h ∈ Icc 1 (M - 1), ∑ t ∈ range (M - h), eChar (f (t + h) - f t)‖ :=
          Complex.re_le_norm _
      _ <= ∑ h ∈ Icc 1 (M - 1), ‖∑ t ∈ range (M - h), eChar (f (t + h) - f t)‖ :=
          norm_sum_le _ _
      _ <= ∑ h ∈ Icc 1 (T - 1), ‖∑ t ∈ range (M - h), eChar (f (t + h) - f t)‖ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro h hh; rw [mem_Icc] at hh ⊢; omega
          · intro _ _ _; exact norm_nonneg _
  linarith
def iterDiff : ∀ {r : ℕ}, (ℕ -> ℝ) -> (Fin r -> ℕ) -> (ℕ -> ℝ)
  | 0, f, _ => f
  | _ + 1, f, h => iterDiff (fun t => f (t + h 0) - f t) (fun i => h i.succ)
lemma iterDiff_snoc {r : ℕ} (f : ℕ -> ℝ) (h : Fin r -> ℕ) (h':ℕ) (t:ℕ) :
    iterDiff f (Fin.snoc h h') t =
      iterDiff f h (t + h') - iterDiff f h t := by
  induction r generalizing f with
  | zero =>
    simp [iterDiff, Fin.snoc]
  | succ r ih =>
    have h0 : (Fin.snoc h h' : Fin (r + 2) -> ℕ) 0 = h 0 := by simp [Fin.snoc]
    have hsucc : (fun i : Fin (r + 1) => (Fin.snoc h h' : Fin (r + 2) -> ℕ) i.succ) =
        Fin.snoc (fun i : Fin r => h i.succ) h' := by
      ext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc]
      | cast j =>
        simp only [Fin.snoc_castSucc]
        have : j.castSucc.succ = j.succ.castSucc := by ext; simp
        rw [this, Fin.snoc_castSucc]
    change iterDiff (fun s => f (s + (Fin.snoc h h' : Fin (r + 2) -> ℕ) 0) - f s)
      (fun i : Fin (r + 1) => (Fin.snoc h h' : Fin (r + 2) -> ℕ) i.succ) t =
      iterDiff (fun s => f (s + h 0) - f s) (fun i => h i.succ) (t + h') -
      iterDiff (fun s => f (s + h 0) - f s) (fun i => h i.succ) t
    rw [h0, hsucc]
    exact ih (fun s => f (s + h 0) - f s) (fun i => h i.succ)
lemma weyl_diff_iter (r:ℕ) (hr : 1 <= r) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (T M:ℕ), 1 <= T -> M <= T -> ∀ f : ℕ -> ℝ,
        ‖∑ t ∈ range M, eChar (f t)‖ ^ (2 ^ r) ≤
          A * (T:ℝ) ^ (2 ^ r - 1) +
          B * (T:ℝ) ^ (2 ^ r - r - 1) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 (T - 1)),
              ‖∑ t ∈ range (M - ∑ i : Fin r, h i), eChar (iterDiff f h t)‖ := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    intro T M hT hMT f
    have h1 := weyl_square_step hMT f
    simp only [pow_one, Nat.reduceSub, pow_zero, one_mul, mul_one]
    calc ‖∑ t ∈ range M, eChar (f t)‖ ^ 2
       <= (T:ℝ) + 2 * ∑ h ∈ Icc 1 (T - 1),
            ‖∑ t ∈ range (M - h), eChar (f (t + h) - f t)‖ := h1
      _ = (T:ℝ) + 2 * ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => Icc 1 (T - 1)),
            ‖∑ t ∈ range (M - ∑ i : Fin 1, h i), eChar (iterDiff f h t)‖ := by
          congr 2
          refine sum_bij (fun h _ => fun _ : Fin 1 => h) ?_ ?_ ?_ ?_
          · intro h hh; simpa [Fintype.mem_piFinset] using hh
          · intro h1 _ h2 _ heq; exact congrFun heq 0
          · intro g hg
            refine ⟨g 0, ?_, ?_⟩
            · exact (Fintype.mem_piFinset.mp hg) 0
            · ext i; fin_cases i; rfl
          · intro h _; simp [iterDiff]
  | succ r hr ih =>
    rcases ih with ⟨A, B, hA, hB, hih⟩
    refine ⟨2 * A ^ 2 + 2 * B ^ 2, 4 * B ^ 2, by positivity, by positivity, ?_⟩
    intro T M hT hMT f
    have hTpos : (0:ℝ) < T := Nat.cast_pos.mpr hT
    have hT1 : (1:ℝ) <= T := by exact_mod_cast hT
    have hstep := hih T M hT hMT f
    set I_r := Fintype.piFinset (fun _ : Fin r => Icc 1 (T - 1))
    set Sum_r := ∑ h ∈ I_r, ‖∑ t ∈ range (M - ∑ i : Fin r, h i), eChar (iterDiff f h t)‖
    have hpow2 : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
    rw [hpow2, pow_mul]
    have hsq1 : (‖∑ t ∈ range M, eChar (f t)‖ ^ 2 ^ r) ^ 2 ≤
        (A * (T:ℝ) ^ (2 ^ r - 1) + B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep 2
    have hsq2 : (A * (T:ℝ) ^ (2 ^ r - 1) + B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r) ^ 2 ≤
        2 * (A * (T:ℝ) ^ (2 ^ r - 1)) ^ 2 + 2 * (B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r) ^ 2 := by
      nlinarith [sq_nonneg (A * (T:ℝ) ^ (2 ^ r - 1) - B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r)]
    have hcard_Ir : (I_r.card:ℝ) <= (T:ℝ) ^ r := by
      have hc : I_r.card = (T - 1) ^ r := by
        simp [I_r, Fintype.card_piFinset, Nat.card_Icc]
      rw [hc]
      exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le T 1) r
    have hCS : Sum_r ^ 2 <= (T:ℝ) ^ r *
        ∑ h ∈ I_r, ‖∑ t ∈ range (M - ∑ i : Fin r, h i), eChar (iterDiff f h t)‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := I_r)
        (f := fun h => ‖∑ t ∈ range (M - ∑ i : Fin r, h i), eChar (iterDiff f h t)‖)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_Ir (sum_nonneg (fun _ _ => sq_nonneg _)))
    have hinner : ∑ h ∈ I_r, ‖∑ t ∈ range (M - ∑ i : Fin r, h i), eChar (iterDiff f h t)‖ ^ 2 ≤
        (T:ℝ) ^ (r + 1) + 2 * ∑ h ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 (T - 1)),
          ‖∑ t ∈ range (M - ∑ i : Fin (r + 1), h i), eChar (iterDiff f h t)‖ := by
      calc ∑ h ∈ I_r, ‖∑ t ∈ range (M - ∑ i : Fin r, h i), eChar (iterDiff f h t)‖ ^ 2
         <= ∑ h ∈ I_r, ((T:ℝ) + 2 * ∑ h' ∈ Icc 1 (T - 1),
              ‖∑ t ∈ range (M - ∑ i : Fin r, h i - h'),
                eChar (iterDiff f h (t + h') - iterDiff f h t)‖) := by
            apply sum_le_sum
            intro h _
            exact weyl_square_step (le_trans (Nat.sub_le _ _) hMT) (iterDiff f h)
        _ = (I_r.card:ℝ) * (T:ℝ) + 2 * ∑ h ∈ I_r, ∑ h' ∈ Icc 1 (T - 1),
              ‖∑ t ∈ range (M - ∑ i : Fin r, h i - h'),
                eChar (iterDiff f h (t + h') - iterDiff f h t)‖ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, <- mul_sum]
        _ <= (T:ℝ) ^ (r + 1) + 2 * ∑ h ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 (T - 1)),
              ‖∑ t ∈ range (M - ∑ i : Fin (r + 1), h i), eChar (iterDiff f h t)‖ := by
            have hTpow : (I_r.card:ℝ) * (T:ℝ) <= (T:ℝ) ^ (r + 1) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_right hcard_Ir hTpos.le
            have hbij_sum : ∑ h ∈ I_r, ∑ h' ∈ Icc 1 (T - 1),
                ‖∑ t ∈ range (M - ∑ i : Fin r, h i - h'),
                  eChar (iterDiff f h (t + h') - iterDiff f h t)‖ =
                ∑ g ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 (T - 1)),
                  ‖∑ t ∈ range (M - ∑ i : Fin (r + 1), g i), eChar (iterDiff f g t)‖ := by
              rw [← sum_product']
              refine sum_bij (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
              · rintro ⟨h, h'⟩ hp
                rw [mem_product] at hp
                rw [Fintype.mem_piFinset]
                intro i
                cases i using Fin.lastCases with
                | last => simpa [Fin.snoc] using hp.2
                | cast j => simpa [Fin.snoc] using (Fintype.mem_piFinset.mp hp.1) j
              · rintro ⟨h1, h1'⟩ _ ⟨h2, h2'⟩ _ heq
                ext i
                · have := congrFun heq i.castSucc; simpa [Fin.snoc] using this
                · have := congrFun heq (Fin.last r); simpa [Fin.snoc] using this
              · intro g hg
                refine ⟨(Fin.init g, g (Fin.last r)), ?_, Fin.snoc_init_self g⟩
                rw [mem_product, Fintype.mem_piFinset]
                exact ⟨fun j => by simpa [Fin.init] using (Fintype.mem_piFinset.mp hg) j.castSucc,
                  (Fintype.mem_piFinset.mp hg) (Fin.last r)⟩
              · rintro ⟨h, h'⟩ _
                have hsum_eq : ∑ i : Fin (r + 1), Fin.snoc h h' i = (∑ i : Fin r, h i) + h' := by
                  rw [Fin.sum_univ_castSucc]
                  simp [Fin.snoc]
                rw [hsum_eq, Nat.sub_sub]
                congr 1
                apply sum_congr rfl
                intro t _
                rw [iterDiff_snoc]
            rw [hbij_sum]
            linarith
    have h2r_ge : r + 1 <= 2 ^ r := by
      have : r < 2 ^ r := Nat.lt_two_pow_self
      omega
    have hexp1 : 2 * (2 ^ r - 1) <= 2 ^ (r + 1) - 1 := by
      rw [pow_succ]; omega
    have hexp2 : 2 * (2 ^ r - r - 1) + r + (r + 1) = 2 ^ (r + 1) - 1 := by
      rw [pow_succ]; omega
    have hexp3 : 2 * (2 ^ r - r - 1) + r = 2 ^ (r + 1) - (r + 1) - 1 := by
      rw [pow_succ]; omega
    have hterm1 : 2 * (A * (T:ℝ) ^ (2 ^ r - 1)) ^ 2 <= 2 * A ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - 1) := by
      rw [mul_pow, <- pow_mul, mul_comm (2 ^ r - 1) 2, <- mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 hexp1) (by positivity)
    set Sum_r1 := ∑ h ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 (T - 1)),
      ‖∑ t ∈ range (M - ∑ i : Fin (r + 1), h i), eChar (iterDiff f h t)‖
    have hterm2 : 2 * (B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r) ^ 2 ≤
        2 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - 1) +
        4 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) * Sum_r1 := by
      have h1 : 2 * (B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r) ^ 2 =
          2 * B ^ 2 * (T:ℝ) ^ (2 * (2 ^ r - r - 1)) * Sum_r ^ 2 := by
        rw [mul_pow, mul_pow, <- pow_mul, mul_comm (2 ^ r - r - 1) 2]; ring
      rw [h1]
      have h2 : Sum_r ^ 2 <= (T:ℝ) ^ r * ((T:ℝ) ^ (r + 1) + 2 * Sum_r1) :=
        le_trans hCS (mul_le_mul_of_nonneg_left hinner (by positivity))
      calc 2 * B ^ 2 * (T:ℝ) ^ (2 * (2 ^ r - r - 1)) * Sum_r ^ 2
         <= 2 * B ^ 2 * (T:ℝ) ^ (2 * (2 ^ r - r - 1)) * ((T:ℝ) ^ r * ((T:ℝ) ^ (r + 1) + 2 * Sum_r1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * B ^ 2 * (T:ℝ) ^ (2 * (2 ^ r - r - 1) + r + (r + 1)) +
            4 * B ^ 2 * (T:ℝ) ^ (2 * (2 ^ r - r - 1) + r) * Sum_r1 := by
            rw [pow_add, pow_add]; ring
        _ = 2 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - 1) +
            4 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) * Sum_r1 := by
            rw [hexp2, hexp3]
    calc (‖∑ t ∈ range M, eChar (f t)‖ ^ 2 ^ r) ^ 2
       <= 2 * (A * (T:ℝ) ^ (2 ^ r - 1)) ^ 2 + 2 * (B * (T:ℝ) ^ (2 ^ r - r - 1) * Sum_r) ^ 2 :=
          le_trans hsq1 hsq2
      _ <= 2 * A ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - 1) +
          (2 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - 1) +
            4 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) * Sum_r1) := add_le_add hterm1 hterm2
      _ = (2 * A ^ 2 + 2 * B ^ 2) * (T:ℝ) ^ (2 ^ (r + 1) - 1) +
          4 * B ^ 2 * (T:ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) * Sum_r1 := by ring
noncomputable def polyDiff (h:ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (X + C (h:ℝ)) - P
lemma polyDiff_eval (h:ℕ) (P : Polynomial ℝ) (t:ℝ) :
    (polyDiff h P).eval t = P.eval (t + (h:ℝ)) - P.eval t := by
  simp [polyDiff]
lemma polyDiff_coeff_ge {d : ℕ} (hd : 1 <= d) (h:ℕ) (P : Polynomial ℝ)
    (hdeg : ∀ k > d, P.coeff k = 0) :
    (∀ k > d - 1, (polyDiff h P).coeff k = 0) ∧
    (polyDiff h P).coeff (d - 1) = (d:ℝ) * (h:ℝ) * P.coeff d := by
  have hP : P = ∑ j ∈ range (d + 1), C (P.coeff j) * X ^ j := by
    ext k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hk : k < d + 1
    · rw [sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro hk'; exact absurd (mem_range.mpr hk) hk'
    · rw [sum_eq_zero]
      · exact hdeg k (by omega)
      · intro b hb
        have : b < d + 1 := mem_range.mp hb
        have : k ≠ b := by omega
        simp [this]
  have hdiff_eq : polyDiff h P =
      ∑ j ∈ range (d + 1),
        C (P.coeff j) * ((X + C (h:ℝ)) ^ j - X ^ j) := by
    unfold polyDiff
    conv_lhs => rw [hP]
    rw [Polynomial.sum_comp, <- sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp [mul_comp, C_comp, pow_comp, X_comp, mul_sub]
  have hterm_coeff : ∀ j k, ((X + C (h:ℝ)) ^ j - X ^ j).coeff k =
      if k < j then (j.choose k:ℝ) * (h:ℝ) ^ (j - k) else 0 := by
    intro j k
    rw [add_pow, coeff_sub, finsetSum_coeff, coeff_X_pow]
    have hbin : ∑ m ∈ range (j + 1),
        (X ^ m * C (h:ℝ) ^ (j - m) * ((j.choose m:ℕ) : Polynomial ℝ)).coeff k =
        if k <= j then (j.choose k:ℝ) * (h:ℝ) ^ (j - k) else 0 := by
      by_cases hkj : k <= j
      · rw [if_pos hkj, sum_eq_single k]
        · rw [← C_pow, <- C_eq_natCast, mul_assoc, <- C_mul,
            mul_comm (X ^ k), coeff_C_mul, coeff_X_pow_self, mul_one,
            mul_comm]
        · intro m _ hmk
          rw [← C_pow, <- C_eq_natCast, mul_assoc, <- C_mul,
            mul_comm (X ^ m), coeff_C_mul, coeff_X_pow,
            if_neg hmk.symm, mul_zero]
        · intro hk'; exact absurd (mem_range.mpr (by omega)) hk'
      · rw [if_neg hkj, sum_eq_zero]
        intro m hm
        have hm' : m <= j := by have := mem_range.mp hm; omega
        have hmk : k ≠ m := by omega
        rw [← C_pow, <- C_eq_natCast, mul_assoc, <- C_mul,
          mul_comm (X ^ m), coeff_C_mul, coeff_X_pow,
          if_neg hmk, mul_zero]
    rw [hbin]
    by_cases hlt : k < j
    · rw [if_pos hlt, if_pos (le_of_lt hlt), if_neg (by omega), sub_zero]
    · by_cases heq : k = j
      · subst heq; simp
      · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), sub_zero]
  constructor
  · intro k hk
    rw [hdiff_eq, finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    rw [coeff_C_mul, hterm_coeff]
    have hj' : j < d + 1 := mem_range.mp hj
    rw [if_neg (by omega), mul_zero]
  · rw [hdiff_eq, finsetSum_coeff]
    rw [sum_eq_single d]
    · rw [coeff_C_mul, hterm_coeff, if_pos (by omega)]
      have hch : d.choose (d - 1) = d := by
        cases d with
        | zero => omega
        | succ n => simp [Nat.choose_succ_self_right]
      rw [hch, show d - (d - 1) = 1 by omega, pow_one]; ring
    · intro j hj hjd
      rw [coeff_C_mul, hterm_coeff]
      have hj' : j < d + 1 := mem_range.mp hj
      rw [if_neg (by omega), mul_zero]
    · intro hd'; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) hd'
lemma iterDiff_poly {d : ℕ} (hd : 2 <= d) (P : Polynomial ℝ) (hdeg : ∀ k > d, P.coeff k = 0)
    (h : Fin (d - 1) -> ℕ) :
    ∃ γ : ℝ, ∀ t : ℕ,
      iterDiff (fun n : ℕ => P.eval (n:ℝ)) h t =
        ((d.factorial:ℝ) * (∏ i : Fin (d - 1), (h i:ℝ)) * P.coeff d) * (t:ℝ) + γ := by
  have hgen : ∀ (r:ℕ), r < d -> ∀ (Q : Polynomial ℝ) (d0:ℕ), r < d0 →
      (∀ k > d0, Q.coeff k = 0) -> ∀ (hs : Fin r -> ℕ),
        ∃ R : Polynomial ℝ,
          (∀ k > d0 - r, R.coeff k = 0) ∧
          R.coeff (d0 - r) * ((d0 - r).factorial:ℝ) =
            (d0.factorial:ℝ) * (∏ i : Fin r, (hs i:ℝ)) * Q.coeff d0 ∧
          ∀ t : ℕ, iterDiff (fun n : ℕ => Q.eval (n:ℝ)) hs t = R.eval (t:ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _ Q d0 _ hQ _
      refine ⟨Q, by simpa using hQ, by simp [mul_comm], fun t => rfl⟩
    | succ r ih =>
      intro _ Q d0 hrd0 hQ hs
      have h1 := polyDiff_coeff_ge (by omega : 1 <= d0) (hs 0) Q hQ
      rcases ih (by omega) (polyDiff (hs 0) Q) (d0 - 1) (by omega) h1.1 (fun i => hs i.succ) with
        ⟨R, hRdeg, hRlead, hReval⟩
      refine ⟨R, ?_, ?_, ?_⟩
      · intro k hk; exact hRdeg k (by omega)
      · rw [show d0 - (r + 1) = d0 - 1 - r by omega]
        rw [hRlead, h1.2]
        have hfac : (d0.factorial:ℝ) = (d0:ℝ) * ((d0 - 1).factorial:ℝ) := by
          cases d0 with
          | zero => omega
          | succ n => simp [Nat.factorial_succ]
        rw [hfac, Fin.prod_univ_succ]
        ring
      · intro t
        simp only [iterDiff]
        have hfeq : (fun s : ℕ => Q.eval ((s + hs 0:ℕ):ℝ) - Q.eval (s:ℝ)) =
            (fun s : ℕ => (polyDiff (hs 0) Q).eval (s:ℝ)) := by
          ext s; rw [polyDiff_eval]; push_cast; rfl
        rw [hfeq, hReval t]
  rcases hgen (d - 1) (by omega) P d (by omega) hdeg h with ⟨R, hRdeg, hRlead, hReval⟩
  have hd1 : d - (d - 1) = 1 := by omega
  rw [hd1, Nat.factorial_one, Nat.cast_one, mul_one] at hRlead
  rw [hd1] at hRdeg
  refine ⟨R.coeff 0, fun t => ?_⟩
  rw [hReval t]
  have hRlin : R = C (R.coeff 0) + C (R.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [hRdeg (k + 2) (by omega)]
  conv_lhs => rw [hRlin]
  simp only [eval_add, eval_mul, eval_C, eval_X, hRlead]; ring
lemma card_prod_eq_le_divisors_pow (r:ℕ) (T m:ℕ) (hm : 1 <= m) :
    ((Fintype.piFinset (fun _ : Fin r => Icc 1 T)).filter
      (fun h => ∏ i : Fin r, h i = m)).card <= (Nat.divisors m).card ^ r := by
  induction r generalizing m with
  | zero =>
    simp only [pow_zero]
    exact card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
  | succ r ih =>
    set S := (Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 T)).filter
      (fun h => ∏ i : Fin (r + 1), h i = m)
    have hsub : S ⊆ m.divisors.biUnion (fun a => S.filter (fun h => h 0 = a)) := by
      intro h hh
      rw [mem_biUnion]
      refine ⟨h 0, ?_, mem_filter.mpr ⟨hh, rfl⟩⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      have hprod := (mem_filter.mp hh).2
      rw [Fin.prod_univ_succ] at hprod
      exact ⟨∏ i : Fin r, h i.succ, hprod.symm⟩
    calc S.card <= (m.divisors.biUnion (fun a => S.filter (fun h => h 0 = a))).card :=
          card_le_card hsub
      _ <= ∑ a ∈ m.divisors, (S.filter (fun h => h 0 = a)).card := card_biUnion_le
      _ <= ∑ _a ∈ m.divisors, (Nat.divisors m).card ^ r := by
          apply sum_le_sum
          intro a ha
          have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha).1
          have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
          have hma_pos : 1 <= m / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
          have hinj : (S.filter (fun h => h 0 = a)).card ≤
              ((Fintype.piFinset (fun _ : Fin r => Icc 1 T)).filter
                (fun g => ∏ i : Fin r, g i = m / a)).card := by
            apply card_le_card_of_injOn (fun h => fun i : Fin r => h i.succ)
            · intro h hh
              rw [mem_coe, mem_filter] at hh ⊢
              rw [mem_filter] at hh
              refine ⟨Fintype.mem_piFinset.mpr (fun i => (Fintype.mem_piFinset.mp hh.1.1) i.succ), ?_⟩
              have hprod := hh.1.2
              rw [Fin.prod_univ_succ, hh.2] at hprod
              exact Nat.eq_div_of_mul_eq_right ha_pos.ne' hprod
            · intro h1 hh1 h2 hh2 heq
              ext i
              cases i using Fin.cases with
              | zero =>
                rw [mem_coe, mem_filter] at hh1 hh2
                rw [hh1.2, hh2.2]
              | succ j => exact congrFun heq j
          have hdiv_sub : (m / a).divisors ⊆ m.divisors := by
            intro d hd
            rw [Nat.mem_divisors] at hd ⊢
            exact ⟨dvd_trans hd.1 (Nat.div_dvd_of_dvd ha_dvd), by omega⟩
          exact le_trans hinj (le_trans (ih (m / a) hma_pos) (Nat.pow_le_pow_left (card_le_card hdiv_sub) r))
      _ = (Nat.divisors m).card ^ (r + 1) := by
          rw [sum_const, smul_eq_mul, pow_succ']
lemma harmonic_le_one_add_log {Q : ℕ} (hQ : 1 <= Q) :
    ∑ j ∈ Icc 1 Q, (1:ℝ) / (j:ℝ) <= 1 + log (Q:ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base => simp
  | succ Q hQ ih =>
    have hIcc : Icc 1 (Q + 1) = insert (Q + 1) (Icc 1 Q) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hQpos : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
    have hlog : (1:ℝ) / ((Q + 1:ℕ):ℝ) <= log ((Q + 1:ℕ):ℝ) - log (Q:ℝ) := by
      rw [← log_div (by positivity) hQpos.ne']
      have h1 : 1 - (Q:ℝ) / ((Q + 1:ℕ):ℝ) <= log (((Q + 1:ℕ):ℝ) / (Q:ℝ)) := by
        have hinv := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < ((Q + 1:ℕ):ℝ) / (Q:ℝ) by positivity)
        rwa [inv_div] at hinv
      have h2 : 1 - (Q:ℝ) / ((Q + 1:ℕ):ℝ) = 1 / ((Q + 1:ℕ):ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith
lemma sum_weylTerm_le {K Q : ℕ} {T : ℝ} (hQ : 1 <= Q) (hT : 0 <= T)
    (A:ℤ) (hcop : Nat.Coprime A.natAbs Q) :
    ∑ n ∈ Icc 1 K, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) ≤
      (K:ℝ) * T / (Q:ℝ) + ((K:ℝ) + (Q:ℝ)) * (1 + log (Q:ℝ)) := by
  have hQpos : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  set S0 := (Icc 1 K).filter (fun n => n % Q = 0)
  set S1 := (Icc 1 K).filter (fun n => n % Q ≠ 0)
  have hsplit : ∑ n ∈ Icc 1 K, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) =
      (∑ n ∈ S0, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ))) +
      (∑ n ∈ S1, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ))) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 K) (fun n => n % Q = 0)]
  rw [hsplit]
  have hS0 : ∑ n ∈ S0, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) <= (K:ℝ) * T / (Q:ℝ) := by
    have hcard : S0.card <= K / Q := by
      have hinj : S0.card <= (Icc 1 (K / Q)).card := by
        apply card_le_card_of_injOn (fun n => n / Q)
        · intro n hn
          rw [mem_coe, mem_filter, mem_Icc] at hn
          rw [mem_coe, mem_Icc]
          have hdvd : Q ∣ n := Nat.dvd_of_mod_eq_zero hn.2
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hQ, Nat.div_le_div_right hn.1.2⟩
        · intro n1 hn1 n2 hn2 heq
          rw [mem_coe, mem_filter] at hn1 hn2
          have h1 := Nat.div_add_mod n1 Q
          have h2 := Nat.div_add_mod n2 Q
          dsimp only at heq
          rw [hn1.2, heq] at h1; rw [hn2.2] at h2; omega
      simpa [Nat.card_Icc] using hinj
    have hterm_le : ∀ n ∈ S0, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) <= T := by
      intro n _; unfold weylTerm; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    calc ∑ n ∈ S0, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ))
       <= ∑ _n ∈ S0, T := sum_le_sum hterm_le
      _ = (S0.card:ℝ) * T := by simp
      _ <= ((K / Q:ℕ):ℝ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hT
      _ <= ((K:ℝ) / (Q:ℝ)) * T := by
          apply mul_le_mul_of_nonneg_right _ hT
          rw [le_div_iff₀ hQpos]
          exact_mod_cast Nat.div_mul_le_self K Q
      _ = (K:ℝ) * T / (Q:ℝ) := by ring
  have hS1 : ∑ n ∈ S1, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) ≤
      ((K:ℝ) + (Q:ℝ)) * (1 + log (Q:ℝ)) := by
    have hsum_emb : ∑ n ∈ S1, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) ≤
        ∑ b ∈ range (K / Q + 1), ∑ s ∈ Ico 1 Q,
          weylTerm T ((s:ℝ) * (A:ℝ) / (Q:ℝ)) := by
      rw [← sum_product']
      have hmap_eq : ∀ n ∈ S1, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ)) =
          weylTerm T (((n % Q:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) := by
        intro n _
        have h1 : (n:ℝ) = ((n / Q:ℕ):ℝ) * (Q:ℝ) + ((n % Q:ℕ):ℝ) := by
          have := Nat.div_add_mod n Q; rw [mul_comm] at this; exact_mod_cast this.symm
        have h2 : (n:ℝ) * (A:ℝ) / (Q:ℝ) =
            ((n % Q:ℕ):ℝ) * (A:ℝ) / (Q:ℝ) + ((((n / Q:ℕ):ℤ) * A:ℤ):ℝ) := by
          rw [h1, Int.cast_mul, Int.cast_natCast]; field_simp [hQpos.ne']; ring
        unfold weylTerm
        rw [h2, distToInt_add_int]
      rw [sum_congr rfl hmap_eq]
      have hinj : Set.InjOn (fun n => (n / Q, n % Q)) (S1 : Set ℕ) := by
        intro n1 _ n2 _ heq
        have h1 : n1 / Q = n2 / Q := (Prod.mk.inj heq).1
        have h2 : n1 % Q = n2 % Q := (Prod.mk.inj heq).2
        have hdm1 := Nat.div_add_mod n1 Q; have hdm2 := Nat.div_add_mod n2 Q
        rw [h1, h2] at hdm1; linarith
      have himg_sub : S1.image (fun n => (n / Q, n % Q)) ⊆
          range (K / Q + 1) ×ˢ Ico 1 Q := by
        intro p hp
        rcases mem_image.mp hp with ⟨n, hn, rfl⟩
        rw [mem_filter, mem_Icc] at hn
        rw [mem_product, mem_range, mem_Ico]
        exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2),
          ⟨Nat.pos_of_ne_zero hn.2, Nat.mod_lt n hQ⟩⟩
      rw [← sum_image (f := fun p : ℕ × ℕ => weylTerm T ((p.2:ℝ) * (A:ℝ) / (Q:ℝ))) hinj]
      exact sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => weylTerm_nonneg hT _)
    have hinner_Q : ∑ s ∈ Ico 1 Q, weylTerm T ((s:ℝ) * (A:ℝ) / (Q:ℝ)) ≤
        (Q:ℝ) * (1 + log (Q:ℝ)) := by
      have hbij : ∑ s ∈ Ico 1 Q, weylTerm T ((s:ℝ) * (A:ℝ) / (Q:ℝ)) =
          ∑ r ∈ Ico 1 Q, weylTerm T ((r:ℝ) / (Q:ℝ)) := by
        have : NeZero Q := ⟨by omega⟩
        let u_unit : (ZMod Q)ˣ := ZMod.unitOfCoprime A.natAbs hcop
        let aZ : ZMod Q := (A : ZMod Q)
        have ha_unit : IsUnit aZ := by
          rcases Int.natAbs_eq A with hA | hA
          · have : aZ = (u_unit : ZMod Q) := by
              dsimp [aZ, u_unit]; (conv_lhs => rw [hA]); simp
            rw [this]; exact u_unit.isUnit
          · have : aZ = -(u_unit : ZMod Q) := by
              dsimp [aZ, u_unit]; (conv_lhs => rw [hA]); simp
            rw [this]; exact u_unit.isUnit.neg
        rcases ha_unit with ⟨uA, huA⟩
        refine sum_bij (fun s _ => ((s : ZMod Q) * aZ).val) ?_ ?_ ?_ ?_
        · intro s hs
          rw [mem_Ico] at hs ⊢
          refine ⟨?_, ZMod.val_lt _⟩
          by_contra h0
          have hval0 : ((s : ZMod Q) * aZ).val = 0 := by omega
          have hz0 : (s : ZMod Q) * aZ = 0 := (ZMod.val_eq_zero _).mp hval0
          rw [← huA] at hz0
          have hs0 : (s : ZMod Q) = 0 := by
            have := congrArg (· * ((uA⁻¹ : (ZMod Q)ˣ) : ZMod Q)) hz0
            simpa [mul_assoc] using this
          have hsval := (ZMod.val_eq_zero _).mpr hs0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs.2] at hsval
          omega
        · intro s1 hs1 s2 hs2 heq
          rw [mem_Ico] at hs1 hs2
          have hz : (s1 : ZMod Q) * aZ = (s2 : ZMod Q) * aZ := ZMod.val_injective Q heq
          rw [← huA] at hz
          have hs_eq : (s1 : ZMod Q) = (s2 : ZMod Q) := by
            have := congrArg (· * ((uA⁻¹ : (ZMod Q)ˣ) : ZMod Q)) hz
            simpa [mul_assoc] using this
          have h1 := congrArg ZMod.val hs_eq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs1.2, Nat.mod_eq_of_lt hs2.2] at h1
          exact h1
        · intro r hr
          rw [mem_Ico] at hr
          let sz : ZMod Q := (r : ZMod Q) * ((uA⁻¹ : (ZMod Q)ˣ) : ZMod Q)
          refine ⟨sz.val, mem_Ico.mpr ⟨?_, ZMod.val_lt sz⟩, ?_⟩
          · by_contra h0
            have hsz0 : sz = 0 := (ZMod.val_eq_zero _).mp (by omega)
            have hr0 : (r : ZMod Q) = 0 := by
              have := congrArg (· * (uA : ZMod Q)) hsz0
              simpa [sz, mul_assoc] using this
            have hrval := (ZMod.val_eq_zero _).mpr hr0
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr.2] at hrval
            omega
          · rw [ZMod.natCast_zmod_val, <- huA]
            dsimp [sz]
            rw [mul_assoc, Units.inv_mul, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hr.2]
        · intro s _
          set r := ((s : ZMod Q) * aZ).val
          have hmod_z : ((s:ℤ) * A : ZMod Q) = (r : ZMod Q) := by
            dsimp [r, aZ]; rw [ZMod.natCast_zmod_val]; push_cast; rfl
          have hdvd : (Q:ℤ) ∣ (s:ℤ) * A - (r:ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast at hmod_z ⊢; exact sub_eq_zero.mpr hmod_z
          rcases hdvd with ⟨k, hk⟩
          have hreal : (s:ℝ) * (A:ℝ) / (Q:ℝ) = (r:ℝ) / (Q:ℝ) + (k:ℝ) := by
            have hk_r : (s:ℝ) * (A:ℝ) - (r:ℝ) = (Q:ℝ) * (k:ℝ) := by exact_mod_cast hk
            field_simp [hQpos.ne']; linarith
          unfold weylTerm; rw [hreal, distToInt_add_int]
      rw [hbij]
      have hterm : ∀ r ∈ Ico 1 Q,
          weylTerm T ((r:ℝ) / (Q:ℝ)) <= (Q:ℝ) / (2 * ((min r (Q - r):ℕ):ℝ)) := by
        intro r hr
        rw [mem_Ico] at hr
        have hr0 : (0:ℝ) < (r:ℝ) / (Q:ℝ) := div_pos (Nat.cast_pos.mpr hr.1) hQpos
        have hr1 : (r:ℝ) / (Q:ℝ) < 1 := (div_lt_one hQpos).mpr (by exact_mod_cast hr.2)
        have hdist : distToInt ((r:ℝ) / (Q:ℝ)) = ((min r (Q - r):ℕ):ℝ) / (Q:ℝ) := by
          unfold distToInt
          rw [Int.fract_eq_self.mpr ⟨hr0.le, hr1⟩]
          have h1sub : 1 - (r:ℝ) / (Q:ℝ) = ((Q - r:ℕ):ℝ) / (Q:ℝ) := by
            rw [Nat.cast_sub (le_of_lt hr.2)]; field_simp [hQpos.ne']
          rw [h1sub, min_div_div_right hQpos.le]
          congr 1; exact (Nat.cast_min r (Q - r)).symm
        have hmpos : (0:ℝ) < ((min r (Q - r):ℕ):ℝ) := by
          exact_mod_cast lt_min hr.1 (Nat.sub_pos_of_lt hr.2)
        have hdpos : distToInt ((r:ℝ) / (Q:ℝ)) ≠ 0 := by
          rw [hdist]; exact (div_pos hmpos hQpos).ne'
        unfold weylTerm
        rw [if_neg hdpos]
        refine le_trans (min_le_right _ _) ?_
        rw [hdist]
        field_simp [hQpos.ne', hmpos.ne']; exact le_rfl
      calc ∑ r ∈ Ico 1 Q, weylTerm T ((r:ℝ) / (Q:ℝ))
         <= ∑ r ∈ Ico 1 Q, (Q:ℝ) / (2 * ((min r (Q - r):ℕ):ℝ)) := sum_le_sum hterm
        _ <= ∑ r ∈ Ico 1 Q, ((Q:ℝ) / (2 * (r:ℝ)) + (Q:ℝ) / (2 * ((Q - r:ℕ):ℝ))) := by
            apply sum_le_sum
            intro r hr
            rw [mem_Ico] at hr
            have h1 : (0:ℝ) < (r:ℝ) := Nat.cast_pos.mpr hr.1
            have h2 : (0:ℝ) < ((Q - r:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr.2)
            by_cases hle : r <= Q - r
            · rw [min_eq_left hle]
              linarith [div_nonneg hQpos.le (by linarith : (0:ℝ) <= 2 * ((Q - r:ℕ):ℝ))]
            · rw [min_eq_right (le_of_not_ge hle)]
              linarith [div_nonneg hQpos.le (by linarith : (0:ℝ) <= 2 * (r:ℝ))]
        _ = (Q:ℝ) * ∑ r ∈ Ico 1 Q, (1:ℝ) / (r:ℝ) := by
            rw [sum_add_distrib]
            have hsym : ∑ r ∈ Ico 1 Q, (Q:ℝ) / (2 * ((Q - r:ℕ):ℝ)) =
                ∑ r ∈ Ico 1 Q, (Q:ℝ) / (2 * (r:ℝ)) := by
              refine sum_bij (fun r _ => Q - r) ?_ ?_ ?_ ?_
              · intro r hr; rw [mem_Ico] at hr ⊢; omega
              · intro r1 hr1 r2 hr2 heq; rw [mem_Ico] at hr1 hr2; omega
              · intro r hr; rw [mem_Ico] at hr; exact ⟨Q - r, mem_Ico.mpr (by omega), by omega⟩
              · intro r _; rfl
            rw [hsym, <- two_mul, mul_sum, mul_sum]
            apply sum_congr rfl
            intro r hr
            have hrpos : (0:ℝ) < r := Nat.cast_pos.mpr (mem_Ico.mp hr).1
            field_simp [hrpos.ne']
        _ <= (Q:ℝ) * ∑ r ∈ Icc 1 Q, (1:ℝ) / (r:ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hQpos.le
            exact sum_le_sum_of_subset_of_nonneg (fun r hr => mem_Icc.mpr ⟨(mem_Ico.mp hr).1, le_of_lt (mem_Ico.mp hr).2⟩)
              (fun _ _ _ => by positivity)
        _ <= (Q:ℝ) * (1 + log (Q:ℝ)) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hQ) hQpos.le
    calc ∑ n ∈ S1, weylTerm T ((n:ℝ) * (A:ℝ) / (Q:ℝ))
       <= ∑ _b ∈ range (K / Q + 1), ∑ s ∈ Ico 1 Q,
            weylTerm T ((s:ℝ) * (A:ℝ) / (Q:ℝ)) := hsum_emb
      _ = ((K / Q + 1:ℕ):ℝ) * ∑ s ∈ Ico 1 Q, weylTerm T ((s:ℝ) * (A:ℝ) / (Q:ℝ)) := by
          simp
      _ <= ((K:ℝ) / (Q:ℝ) + 1) * ((Q:ℝ) * (1 + log (Q:ℝ))) := by
          apply mul_le_mul _ hinner_Q
            (sum_nonneg (fun _ _ => weylTerm_nonneg hT _)) (by positivity)
          push_cast
          have : ((K / Q:ℕ):ℝ) <= (K:ℝ) / (Q:ℝ) := by
            rw [le_div_iff₀ hQpos]; exact_mod_cast Nat.div_mul_le_self K Q
          linarith
      _ = ((K:ℝ) + (Q:ℝ)) * (1 + log (Q:ℝ)) := by field_simp [hQpos.ne']
  linarith
theorem weyl_ineq (d:ℕ) (hd : 2 <= d) (ν:ℝ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T Q:ℕ) (A:ℤ) (P : Polynomial ℝ),
      1 <= T -> 1 <= Q -> Nat.Coprime A.natAbs Q →
      (∀ k > d, P.coeff k = 0) -> P.coeff d = (A:ℝ) / (Q:ℝ) →
      (‖∑ t ∈ range T, eChar (P.eval (t:ℝ))‖ / (T:ℝ)) ^ (2 ^ (d - 1)) ≤
        C * (1 / (T:ℝ) + (T:ℝ) ^ (((d - 1) ^ 2:ℕ) * ν) *
          (1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (T:ℝ) +
            (Q:ℝ) * (1 + log (Q:ℝ)) / (T:ℝ) ^ d)) := by
  rcases weyl_diff_iter (d - 1) (by omega) with ⟨A0, B0, hA0, hB0, hdiff⟩
  rcases card_divisors_le ν hν with ⟨Cd, hCd, hdiv⟩
  set C := max A0 (B0 * Cd ^ (d - 1) * (d.factorial:ℝ))
  have hCpos : 0 < C := lt_of_lt_of_le hA0 (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro T Q A P hT hQ hcop hdeg hlead
  have hTpos : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hQpos : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  have hT1 : (1:ℝ) <= T := by exact_mod_cast hT
  have hQ1 : (1:ℝ) <= Q := by exact_mod_cast hQ
  have hlogQ : 0 <= log (Q:ℝ) := log_nonneg hQ1
  set r := d - 1
  have hr1 : 1 <= r := by omega
  have hr_add : r + 1 = d := by omega
  have hw := hdiff T T hT le_rfl (fun t => P.eval (t:ℝ))
  set I_r := Fintype.piFinset (fun _ : Fin r => Icc 1 (T - 1))
  have hinner : ∑ h ∈ I_r,
      ‖∑ t ∈ range (T - ∑ i : Fin r, h i), eChar (iterDiff (fun n => P.eval (n:ℝ)) h t)‖ ≤
      ∑ h ∈ I_r, weylTerm (T:ℝ) (((d.factorial * ∏ i : Fin r, h i:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) := by
    apply sum_le_sum
    intro h _
    rcases iterDiff_poly hd P hdeg h with ⟨γ, hγ⟩
    have heq_sum : ∑ t ∈ range (T - ∑ i : Fin r, h i),
        eChar (iterDiff (fun n => P.eval (n:ℝ)) h t) =
        ∑ t ∈ range (T - ∑ i : Fin r, h i),
          eChar ((((d.factorial * ∏ i : Fin r, h i:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) * (t:ℝ) + γ) := by
      apply sum_congr rfl
      intro t _
      rw [hγ t, hlead]; congr 1; push_cast; ring
    rw [heq_sum]
    exact le_trans (geom_sum_eChar_le _ _ _) (weylTerm_mono (by exact_mod_cast Nat.sub_le T _) _)
  have hgroup : ∑ h ∈ I_r,
      weylTerm (T:ℝ) (((d.factorial * ∏ i : Fin r, h i:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) ≤
      Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) *
        ∑ n ∈ Icc 1 (d.factorial * T ^ r), weylTerm (T:ℝ) ((n:ℝ) * (A:ℝ) / (Q:ℝ)) := by
    have hfiber : ∑ h ∈ I_r,
        weylTerm (T:ℝ) (((d.factorial * ∏ i : Fin r, h i:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) =
        ∑ m ∈ Icc 1 (T ^ r),
          ((I_r.filter (fun h => ∏ i : Fin r, h i = m)).card:ℝ) *
            weylTerm (T:ℝ) (((d.factorial * m:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) := by
      rw [← sum_fiberwise_of_maps_to (g := fun h => ∏ i : Fin r, h i) (t := Icc 1 (T ^ r))]
      · apply sum_congr rfl
        intro m _
        rw [sum_congr rfl (fun h hh => by rw [(mem_filter.mp hh).2]),
          sum_const, nsmul_eq_mul]
      · intro h hh
        rw [Fintype.mem_piFinset] at hh
        rw [mem_Icc]
        constructor
        · exact one_le_prod' (fun i _ => (mem_Icc.mp (hh i)).1)
        · calc ∏ i : Fin r, h i <= ∏ _i : Fin r, T :=
                prod_le_prod' (fun i _ => le_trans (mem_Icc.mp (hh i)).2 (Nat.sub_le T 1))
            _ = T ^ r := by simp
    rw [hfiber]
    have hcoeff_le : ∀ m ∈ Icc 1 (T ^ r),
        ((I_r.filter (fun h => ∏ i : Fin r, h i = m)).card:ℝ) ≤
          Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) := by
      intro m hm
      rw [mem_Icc] at hm
      have h1 : ((I_r.filter (fun h => ∏ i : Fin r, h i = m)).card:ℝ) ≤
          ((Nat.divisors m).card:ℝ) ^ r := by
        exact_mod_cast card_prod_eq_le_divisors_pow r (T - 1) m hm.1
      have h2 : ((Nat.divisors m).card:ℝ) <= Cd * (m:ℝ) ^ ν := hdiv m hm.1
      have h3 : (m:ℝ) ^ ν <= ((T:ℝ) ^ r) ^ ν := by
        apply rpow_le_rpow (Nat.cast_nonneg m) _ hν.le
        exact_mod_cast hm.2
      calc ((I_r.filter (fun h => ∏ i : Fin r, h i = m)).card:ℝ)
         <= (Cd * ((T:ℝ) ^ r) ^ ν) ^ r :=
            le_trans h1 (pow_le_pow_left₀ (by positivity) (le_trans h2 (mul_le_mul_of_nonneg_left h3 hCd.le)) r)
        _ = Cd ^ r * (((T:ℝ) ^ r) ^ ν) ^ r := mul_pow _ _ _
        _ = Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) := by
            congr 1
            rw [← rpow_natCast (T:ℝ), <- rpow_mul hTpos.le,
             <- rpow_natCast ((T:ℝ) ^ ((r:ℝ) * ν)), <- rpow_mul hTpos.le]
            congr 1; push_cast; ring
    calc ∑ m ∈ Icc 1 (T ^ r),
          ((I_r.filter (fun h => ∏ i : Fin r, h i = m)).card:ℝ) *
            weylTerm (T:ℝ) (((d.factorial * m:ℕ):ℝ) * (A:ℝ) / (Q:ℝ))
       <= ∑ m ∈ Icc 1 (T ^ r),
          (Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν)) *
            weylTerm (T:ℝ) (((d.factorial * m:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) := by
          apply sum_le_sum
          intro m hm
          exact mul_le_mul_of_nonneg_right (hcoeff_le m hm) (weylTerm_nonneg hTpos.le _)
      _ = Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) *
            ∑ m ∈ Icc 1 (T ^ r),
              weylTerm (T:ℝ) (((d.factorial * m:ℕ):ℝ) * (A:ℝ) / (Q:ℝ)) := by
          rw [← mul_sum]
      _ <= Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) *
            ∑ n ∈ Icc 1 (d.factorial * T ^ r),
              weylTerm (T:ℝ) ((n:ℝ) * (A:ℝ) / (Q:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hinj : Function.Injective (fun m : ℕ => d.factorial * m) :=
            mul_right_injective₀ (Nat.factorial_ne_zero d)
          rw [← sum_image (f := fun n : ℕ => weylTerm (T:ℝ) ((n:ℝ) * (A:ℝ) / (Q:ℝ))) (g := fun m : ℕ => d.factorial * m)
            (fun _ _ _ _ h => hinj h)]
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rcases mem_image.mp hn with ⟨m, hm, rfl⟩
            rw [mem_Icc] at hm ⊢
            exact ⟨Nat.mul_pos (Nat.factorial_pos d) hm.1, Nat.mul_le_mul_left _ hm.2⟩
          · intro _ _ _; exact weylTerm_nonneg hTpos.le _
  have hwt := sum_weylTerm_le (K := d.factorial * T ^ r) (Q := Q) (T := (T:ℝ)) hQ hTpos.le A hcop
  rw [div_pow, div_le_iff₀ (pow_pos hTpos _)]
  set W_in : ℝ := ((d.factorial * T ^ r:ℕ):ℝ) * (T:ℝ) / (Q:ℝ) + (((d.factorial * T ^ r:ℕ):ℝ) + (Q:ℝ)) * (1 + log (Q:ℝ))
  set W_out : ℝ := 1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (T:ℝ) + (Q:ℝ) * (1 + log (Q:ℝ)) / (T:ℝ) ^ d
  have hcomb : ‖∑ t ∈ range T, eChar (P.eval (t:ℝ))‖ ^ (2 ^ r) ≤
      A0 * (T:ℝ) ^ (2 ^ r - 1) + B0 * (T:ℝ) ^ (2 ^ r - r - 1) * (Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_in) := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_trans hinner (le_trans hgroup (mul_le_mul_of_nonneg_left hwt (by positivity))))
      (show 0 <= B0 * (T:ℝ) ^ (2 ^ r - r - 1) by positivity)
    linarith
  have h2r_ge : r + 1 <= 2 ^ r := by have : r < 2 ^ r := Nat.lt_two_pow_self; omega
  have hT_pow1 : (T:ℝ) ^ (2 ^ r - 1) = (1 / (T:ℝ)) * (T:ℝ) ^ (2 ^ r) := by
    have : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    field_simp [hTpos.ne']
  have hT_pow2 : (T:ℝ) ^ (2 ^ r - r - 1) * (T:ℝ) ^ d = (T:ℝ) ^ (2 ^ r) := by rw [← pow_add]; congr 1; omega
  have hfac_ge1 : (1:ℝ) <= (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hRHS_le : A0 * (T:ℝ) ^ (2 ^ r - 1) + B0 * (T:ℝ) ^ (2 ^ r - r - 1) * (Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_in) ≤
      C * (1 / (T:ℝ) + (T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_out) * (T:ℝ) ^ (2 ^ r) := by
    have hA_le : A0 <= C := le_max_left _ _
    have hB_le : B0 * Cd ^ r * (d.factorial:ℝ) <= C := le_max_right _ _
    have hterm_inner : W_in <= (d.factorial:ℝ) * (T:ℝ) ^ d * W_out := by
      dsimp [W_in, W_out]; push_cast
      have hTd : (T:ℝ) ^ r * (T:ℝ) = (T:ℝ) ^ d := by rw [← pow_succ, hr_add]
      have h1 : (d.factorial:ℝ) * (T:ℝ) ^ d * (1 / (Q:ℝ)) = (d.factorial:ℝ) * (T:ℝ) ^ r * (T:ℝ) / (Q:ℝ) := by rw [← hTd]; ring
      have h2 : (d.factorial:ℝ) * (T:ℝ) ^ d * ((1 + log (Q:ℝ)) / (T:ℝ)) = (d.factorial:ℝ) * (T:ℝ) ^ r * (1 + log (Q:ℝ)) := by
        rw [← hTd]; field_simp [hTpos.ne']
      have h3 : (d.factorial:ℝ) * (T:ℝ) ^ d * ((Q:ℝ) * (1 + log (Q:ℝ)) / (T:ℝ) ^ d) = (d.factorial:ℝ) * ((Q:ℝ) * (1 + log (Q:ℝ))) := by
        field_simp [hTpos.ne']
      have hQ_le : (Q:ℝ) * (1 + log (Q:ℝ)) <= (d.factorial:ℝ) * ((Q:ℝ) * (1 + log (Q:ℝ))) := le_mul_of_one_le_left (by positivity) hfac_ge1
      linarith
    have hpart1 : A0 * (T:ℝ) ^ (2 ^ r - 1) <= C * (1 / (T:ℝ)) * (T:ℝ) ^ (2 ^ r) := by
      rw [hT_pow1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_le (by positivity)) (by positivity)
    have hpart2 : B0 * (T:ℝ) ^ (2 ^ r - r - 1) * (Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_in) ≤
        C * ((T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_out) * (T:ℝ) ^ (2 ^ r) := by
      calc _ <= B0 * (T:ℝ) ^ (2 ^ r - r - 1) * (Cd ^ r * (T:ℝ) ^ ((r ^ 2:ℕ) * ν) * ((d.factorial:ℝ) * (T:ℝ) ^ d * W_out)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm_inner (by positivity)) (by positivity)
        _ = (B0 * Cd ^ r * (d.factorial:ℝ)) * ((T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_out) * ((T:ℝ) ^ (2 ^ r - r - 1) * (T:ℝ) ^ d) := by ring
        _ = (B0 * Cd ^ r * (d.factorial:ℝ)) * ((T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_out) * (T:ℝ) ^ (2 ^ r) := by rw [hT_pow2]
        _ <= C * ((T:ℝ) ^ ((r ^ 2:ℕ) * ν) * W_out) * (T:ℝ) ^ (2 ^ r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_le (by positivity)) (by positivity)
    linarith
  exact le_trans hcomb hRHS_le
noncomputable def bump (w η x:ℝ) : ℝ :=
  max 0 (min 1 ((w + η - distToInt x) / η))
noncomputable def bumpIco (w η x:ℝ) : ℝ :=
  max 0 (min 1 ((w + η - min x (1 - x)) / η))
lemma bump_nonneg (w η x:ℝ) : 0 <= bump w η x := le_max_left _ _
lemma bump_le_one (w η x:ℝ) : bump w η x <= 1 := max_le zero_le_one (min_le_left _ _)
lemma bump_eq_one_of_le {w η x : ℝ} (hη : 0 < η) (h : distToInt x <= w) :
    bump w η x = 1 := by
  unfold bump
  have h1 : 1 <= (w + η - distToInt x) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]
lemma bump_eq_zero_of_ge {w η x : ℝ} (hη : 0 < η) (h : w + η <= distToInt x) :
    bump w η x = 0 := by
  unfold bump
  have h1 : (w + η - distToInt x) / η <= 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]
lemma indicator_fract_le_bump {η : ℝ} (hη : 0 < η) (x:ℝ) :
    (if Int.fract x < 1 / 2 then (1:ℝ) else 0) <= bump (1 / 4) η (x - 1 / 4) := by
  split_ifs with h
  · apply le_of_eq (bump_eq_one_of_le hη _).symm
    have hfl : 0 <= Int.fract x := Int.fract_nonneg x
    have hmod : distToInt (x - 1 / 4) = distToInt (Int.fract x - 1 / 4) := by
      have hx : x - 1 / 4 = (Int.fract x - 1 / 4) + (⌊x⌋:ℤ) := by
        have := Int.floor_add_fract x; linarith
      rw [hx, distToInt_add_int]
    rw [hmod]
    by_cases hq : 1 / 4 <= Int.fract x
    · unfold distToInt
      rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact le_trans (min_le_left _ _) (by linarith)
    · have h1 : Int.fract x - 1 / 4 = (Int.fract x + 3 / 4) + (-1:ℤ) := by push_cast; ring
      rw [h1, distToInt_add_int]
      unfold distToInt
      rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact le_trans (min_le_right _ _) (by linarith)
  · exact bump_nonneg _ _ _
lemma bump_le_indicator_fract {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) (x:ℝ) :
    bump (1 / 4 - η) η (x - 1 / 4) <= (if Int.fract x < 1 / 2 then (1:ℝ) else 0) := by
  split_ifs with h
  · exact bump_le_one _ _ _
  · push Not at h
    apply le_of_eq (bump_eq_zero_of_ge hη0 _)
    rw [sub_add_cancel]
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    have hmod : distToInt (x - 1 / 4) = distToInt (Int.fract x - 1 / 4) := by
      have hx : x - 1 / 4 = (Int.fract x - 1 / 4) + (⌊x⌋:ℤ) := by
        have := Int.floor_add_fract x; linarith
      rw [hx, distToInt_add_int]
    rw [hmod]
    unfold distToInt
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact le_min (by linarith) (by linarith)
lemma integral_linear_mul_exp {a b : ℝ} {A B c : ℂ} (hc : c ≠ 0) :
    ∫ x in a..b, (A * (x:ℂ) + B) * Complex.exp (c * (x:ℂ)) =
      (((A * (b:ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * (b:ℂ))) -
      (((A * (a:ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * (a:ℂ))) := by
  let F : ℝ -> ℂ := fun x => ((A * (x:ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * (x:ℂ))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (A * (t:ℂ) + B) / c - A / c ^ 2) (A / c) x := by
      have ha : HasDerivAt (fun t : ℝ => A * (t:ℂ) + B) (A * 1) x := (h1.const_mul A).add_const B
      have hb : HasDerivAt (fun t : ℝ => (A * (t:ℂ) + B) / c) (A * 1 / c) x := ha.div_const c
      simpa using hb.sub_const (A / c ^ 2)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t:ℂ))) (Complex.exp (c * (x:ℂ)) * (c * 1)) x :=
      (h1.const_mul c).cexp
    have hprod := hlin.mul hexp
    have hder : (A / c) * Complex.exp (c * (x:ℂ)) +
        ((A * (x:ℂ) + B) / c - A / c ^ 2) * (Complex.exp (c * (x:ℂ)) * (c * 1)) =
        (A * (x:ℂ) + B) * Complex.exp (c * (x:ℂ)) := by
      field_simp [hc]; ring
    rwa [hder] at hprod
  · exact (((continuous_const.mul Complex.continuous_ofReal).add continuous_const).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
lemma bump_trig_approx {w η ε : ℝ} (hw : 0 < w) (hη : 0 < η) (hsum : w + η < 1 / 2) (hε : 0 < ε) :
    ∃ (H:ℕ) (c : ℤ -> ℂ),
      c 0 = ((2 * w + η:ℝ):ℂ) ∧
      (∀ n : ℤ, ‖c n‖ <= 1) ∧
      ∀ x : ℝ, ‖((bump w η x:ℝ):ℂ) - ∑ n ∈ Icc (-(H:ℤ)) (H:ℤ), c n * eChar ((n:ℝ) * x)‖ <= ε := by
  let : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  set gC : ℝ -> ℂ := fun u => (bumpIco w η u:ℂ)
  have hg_cont : Continuous gC := Complex.continuous_ofReal.comp (by
    unfold bumpIco
    exact continuous_const.max (continuous_const.min
      ((continuous_const.sub (continuous_id.min (continuous_const.sub continuous_id))).div_const η)))
  have hg01 : gC 0 = gC 1 := by
    dsimp [gC, bumpIco]; simp
  set fCircle : C(AddCircle (1:ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1:ℝ) 0 gC, AddCircle.liftIco_zero_continuous hg01 hg_cont.continuousOn⟩
  have hf_eval : ∀ x : ℝ, fCircle (x : AddCircle (1:ℝ)) = (bump w η x:ℂ) := by
    intro x
    have hmod : (x : AddCircle (1:ℝ)) = ((Int.fract x:ℝ) : AddCircle (1:ℝ)) := by
      rw [QuotientAddGroup.eq]; refine ⟨-⌊x⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]; ring
    rw [hmod]
    change AddCircle.liftIco (1:ℝ) 0 gC ((Int.fract x:ℝ) : AddCircle (1:ℝ)) = (bump w η x:ℂ)
    unfold AddCircle.liftIco
    simp only [Function.comp_apply,
      AddCircle.equivIco_coe_eq (show Int.fract x ∈ Set.Ico (0:ℝ) (0 + 1) from
        ⟨Int.fract_nonneg x, by linarith [Int.fract_lt_one x]⟩),
      Set.domRestrict_apply]
    rfl
  have hfc_eq : ∀ n : ℤ, fourierCoeff fCircle n =
      ∫ x in (0:ℝ)..(1:ℝ), gC x * Complex.exp (-(2 * Real.pi * Complex.I * (n:ℂ)) * (x:ℂ)) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral fCircle n 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr_ae ?_
    have hmeas : MeasureTheory.volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬ (x ≠ 1)} = 0 by simp [hmeas])] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) <= 1)] at hmem
    rw [smul_eq_mul, fourier_coe_apply]
    have hlift : fCircle (x : AddCircle (1:ℝ)) = gC x := by
      change AddCircle.liftIco (1:ℝ) 0 gC (x : AddCircle (1:ℝ)) = gC x
      unfold AddCircle.liftIco
      simp only [Function.comp_apply,
        AddCircle.equivIco_coe_eq (show x ∈ Set.Ico (0:ℝ) (0 + 1) from ⟨hmem.1.le, by linarith [lt_of_le_of_ne hmem.2 hx]⟩),
        Set.domRestrict_apply]
    rw [hlift, mul_comm]; congr 2; push_cast; ring
  have hb1 : ∀ x ∈ Set.uIcc (0:ℝ) w, bumpIco w η x = 1 := by
    intro x hx; rw [Set.uIcc_of_le hw.le] at hx
    unfold bumpIco
    rw [min_eq_left (by linarith [hx.1, hx.2] : x <= 1 - x)]
    have : 1 <= (w + η - x) / η := (one_le_div hη).mpr (by linarith [hx.2])
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hb2 : ∀ x ∈ Set.uIcc w (w + η), bumpIco w η x = (w + η - x) / η := by
    intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
    unfold bumpIco
    rw [min_eq_left (by linarith [hx.1, hx.2] : x <= 1 - x)]
    have hle1 : (w + η - x) / η <= 1 := (div_le_one hη).mpr (by linarith [hx.1])
    have hge0 : 0 <= (w + η - x) / η := div_nonneg (by linarith [hx.2]) hη.le
    rw [min_eq_right hle1, max_eq_right hge0]
  have hb3 : ∀ x ∈ Set.uIcc (w + η) (1 - w - η), bumpIco w η x = 0 := by
    intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
    unfold bumpIco
    have hmin : w + η <= min x (1 - x) := le_min hx.1 (by linarith [hx.2])
    have hle0 : (w + η - min x (1 - x)) / η <= 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    rw [min_eq_right (le_trans hle0 zero_le_one), max_eq_left hle0]
  have hb4 : ∀ x ∈ Set.uIcc (1 - w - η) (1 - w), bumpIco w η x = (x - (1 - w - η)) / η := by
    intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
    unfold bumpIco
    rw [min_eq_right (by linarith [hx.1, hx.2] : 1 - x <= x)]
    have heq : w + η - (1 - x) = x - (1 - w - η) := by ring
    rw [heq]
    have hle1 : (x - (1 - w - η)) / η <= 1 := (div_le_one hη).mpr (by linarith [hx.2])
    have hge0 : 0 <= (x - (1 - w - η)) / η := div_nonneg (by linarith [hx.1]) hη.le
    rw [min_eq_right hle1, max_eq_right hge0]
  have hb5 : ∀ x ∈ Set.uIcc (1 - w) (1:ℝ), bumpIco w η x = 1 := by
    intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
    unfold bumpIco
    rw [min_eq_right (by linarith [hx.1, hx.2] : 1 - x <= x)]
    have : 1 <= (w + η - (1 - x)) / η := (one_le_div hη).mpr (by linarith [hx.1])
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hnorm_le_one : ∀ n : ℤ, ‖fourierCoeff fCircle n‖ <= 1 := by
    intro n
    rw [hfc_eq n]
    calc ‖∫ x in (0:ℝ)..(1:ℝ), gC x * Complex.exp (-(2 * Real.pi * Complex.I * (n:ℂ)) * (x:ℂ))‖
       <= ∫ x in (0:ℝ)..(1:ℝ), ‖gC x * Complex.exp (-(2 * Real.pi * Complex.I * (n:ℂ)) * (x:ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ <= ∫ _x in (0:ℝ)..(1:ℝ), (1:ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (hg_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.intervalIntegrable _ _
          · exact continuous_const.intervalIntegrable _ _
          · intro x hx
            rw [norm_mul]
            have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (n:ℂ)) * (x:ℂ))‖ = 1 := by
              rw [show -(2 * Real.pi * Complex.I * (n:ℂ)) * (x:ℂ) =
                ((-(2 * Real.pi * (n:ℝ) * x):ℝ):ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hexp, mul_one]
            dsimp [gC]; rw [Complex.norm_real, Real.norm_eq_abs]
            have h0 : 0 <= bumpIco w η x := le_max_left _ _
            have h1 : bumpIco w η x <= 1 := max_le zero_le_one (min_le_left _ _)
            rw [abs_of_nonneg h0]; exact h1
      _ = 1 := by simp
  have hc0 : fourierCoeff fCircle 0 = ((2 * w + η:ℝ):ℂ) := by
    rw [hfc_eq 0]
    simp only [Int.cast_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    have hsplit : ∫ x in (0:ℝ)..(1:ℝ), gC x =
        (∫ x in (0:ℝ)..w, gC x) + (∫ x in w..(w + η), gC x) +
        (∫ x in (w + η)..(1 - w - η), gC x) + (∫ x in (1 - w - η)..(1 - w), gC x) +
        (∫ x in (1 - w)..(1:ℝ), gC x) := by
      have hi : ∀ a b : ℝ, IntervalIntegrable gC volume a b := fun a b => hg_cont.intervalIntegrable a b
      rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 w) (hi w (w + η)),
          intervalIntegral.integral_add_adjacent_intervals (hi 0 (w + η)) (hi (w + η) (1 - w - η)),
          intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - w - η)) (hi (1 - w - η) (1 - w)),
          intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - w)) (hi (1 - w) 1)]
    rw [hsplit]
    have i1 : ∫ x in (0:ℝ)..w, gC x = (w:ℂ) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℂ)) (fun x hx => by dsimp [gC]; rw [hb1 x hx]; simp),
        intervalIntegral.integral_const]; simp
    have i3 : ∫ x in (w + η)..(1 - w - η), gC x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) (fun x hx => by dsimp [gC]; rw [hb3 x hx]; simp)]; simp
    have i5 : ∫ x in (1 - w)..(1:ℝ), gC x = (w:ℂ) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℂ)) (fun x hx => by dsimp [gC]; rw [hb5 x hx]; simp),
        intervalIntegral.integral_const]; simp
    have i2 : ∫ x in w..(w + η), gC x = ((η / 2:ℝ):ℂ) := by
      rw [intervalIntegral.integral_congr (g := fun x => (((w + η - x) / η:ℝ):ℂ)) (fun x hx => by dsimp [gC]; rw [hb2 x hx]),
        intervalIntegral.integral_ofReal]
      congr 1
      have hval : ∫ x in w..(w + η), (w + η - x) / η = η / 2 := by
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -((w + η - t) ^ 2) / (2 * η)) (f' := fun t => (w + η - t) / η) (a := w) (b := w + η)
          (fun x _ => by
            have hd : HasDerivAt (fun t : ℝ => w + η - t) (-1) x := (hasDerivAt_id x).const_sub (w + η)
            exact (((hd.pow 2).neg).div_const (2 * η)).congr_deriv (by norm_num; field_simp [hη.ne']))
          (((continuous_const.sub continuous_id).div_const η).intervalIntegrable _ _)
        rw [hsub]; field_simp [hη.ne']; ring
      exact hval
    have i4 : ∫ x in (1 - w - η)..(1 - w), gC x = ((η / 2:ℝ):ℂ) := by
      rw [intervalIntegral.integral_congr (g := fun x => (((x - (1 - w - η)) / η:ℝ):ℂ)) (fun x hx => by dsimp [gC]; rw [hb4 x hx]),
        intervalIntegral.integral_ofReal]
      congr 1
      have hval : ∫ x in (1 - w - η)..(1 - w), (x - (1 - w - η)) / η = η / 2 := by
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => (t - (1 - w - η)) ^ 2 / (2 * η)) (f' := fun t => (t - (1 - w - η)) / η) (a := 1 - w - η) (b := 1 - w)
          (fun x _ => by
            have hd : HasDerivAt (fun t : ℝ => t - (1 - w - η)) 1 x := (hasDerivAt_id x).sub_const (1 - w - η)
            exact ((hd.pow 2).div_const (2 * η)).congr_deriv (by norm_num; field_simp [hη.ne']))
          (((continuous_id.sub continuous_const).div_const η).intervalIntegrable _ _)
        rw [hsub]; field_simp [hη.ne']; ring
      exact hval
    rw [i1, i2, i3, i4, i5]; push_cast; ring
  have hcn_bound : ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeff fCircle n‖ <= 1 / (Real.pi ^ 2 * η * |(n:ℝ)| ^ 2) := by
    intro n hn
    rw [hfc_eq n]
    set c:ℂ:=-(2 * Real.pi * Complex.I * (n:ℂ))
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn))
    have hcont_prod : Continuous (fun x : ℝ => gC x * Complex.exp (c * (x:ℂ))) :=
      hg_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => gC x * Complex.exp (c * (x:ℂ))) volume a b :=
      fun a b => hcont_prod.intervalIntegrable a b
    have hsplit : ∫ x in (0:ℝ)..(1:ℝ), gC x * Complex.exp (c * (x:ℂ)) =
        (∫ x in (0:ℝ)..w, gC x * Complex.exp (c * (x:ℂ))) +
        (∫ x in w..(w + η), gC x * Complex.exp (c * (x:ℂ))) +
        (∫ x in (w + η)..(1 - w - η), gC x * Complex.exp (c * (x:ℂ))) +
        (∫ x in (1 - w - η)..(1 - w), gC x * Complex.exp (c * (x:ℂ))) +
        (∫ x in (1 - w)..(1:ℝ), gC x * Complex.exp (c * (x:ℂ))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 w) (hi w (w + η)),
          intervalIntegral.integral_add_adjacent_intervals (hi 0 (w + η)) (hi (w + η) (1 - w - η)),
          intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - w - η)) (hi (1 - w - η) (1 - w)),
          intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - w)) (hi (1 - w) 1)]
    rw [hsplit]
    set e1 := Complex.exp (c * (w:ℂ))
    set e2 := Complex.exp (c * ((w + η:ℝ):ℂ))
    set e3 := Complex.exp (c * ((1 - w - η:ℝ):ℂ))
    set e4 := Complex.exp (c * ((1 - w:ℝ):ℂ))
    have hηC : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    have j1 : ∫ x in (0:ℝ)..w, gC x * Complex.exp (c * (x:ℂ)) = (e1 - 1) / c := by
      rw [intervalIntegral.integral_congr (g := fun x => ((0:ℂ) * (x:ℂ) + 1) * Complex.exp (c * (x:ℂ)))
        (fun x hx => by dsimp [gC]; rw [hb1 x hx]; simp)]
      rw [integral_linear_mul_exp hc_ne]; simp [e1]; ring
    have j2 : ∫ x in w..(w + η), gC x * Complex.exp (c * (x:ℂ)) = (e2 - e1) / ((η:ℂ) * c ^ 2) - e1 / c := by
      rw [intervalIntegral.integral_congr (g := fun x => ((-(1 / (η:ℂ))) * (x:ℂ) + ((w:ℂ) + (η:ℂ)) / (η:ℂ)) * Complex.exp (c * (x:ℂ)))
        (fun x hx => by dsimp [gC]; rw [hb2 x hx]; push_cast; field_simp [hηC]; ring)]
      rw [integral_linear_mul_exp hc_ne]; dsimp [e1, e2]; push_cast; field_simp [hc_ne, hηC]; ring
    have j3 : ∫ x in (w + η)..(1 - w - η), gC x * Complex.exp (c * (x:ℂ)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) (fun x hx => by dsimp [gC]; rw [hb3 x hx]; simp)]; simp
    have j4 : ∫ x in (1 - w - η)..(1 - w), gC x * Complex.exp (c * (x:ℂ)) = e4 / c + (e3 - e4) / ((η:ℂ) * c ^ 2) := by
      rw [intervalIntegral.integral_congr (g := fun x => ((1 / (η:ℂ)) * (x:ℂ) + (-(1 - (w:ℂ) - (η:ℂ)) / (η:ℂ))) * Complex.exp (c * (x:ℂ)))
        (fun x hx => by dsimp [gC]; rw [hb4 x hx]; push_cast; field_simp [hηC]; ring)]
      rw [integral_linear_mul_exp hc_ne]; dsimp [e3, e4]; push_cast; field_simp [hc_ne, hηC]; ring
    have j5 : ∫ x in (1 - w)..(1:ℝ), gC x * Complex.exp (c * (x:ℂ)) = (1 - e4) / c := by
      rw [intervalIntegral.integral_congr (g := fun x => ((0:ℂ) * (x:ℂ) + 1) * Complex.exp (c * (x:ℂ)))
        (fun x hx => by dsimp [gC]; rw [hb5 x hx]; simp)]
      rw [integral_linear_mul_exp hc_ne]
      have hexp1 : Complex.exp (c * ((1:ℝ):ℂ)) = 1 := by
        dsimp [c]; rw [mul_one]
        rw [show -(2 * Real.pi * Complex.I * (n:ℂ)) = ((-n:ℤ):ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1]; simp [e4]; ring
    rw [j1, j2, j3, j4, j5]
    have hcancel : (e1 - 1) / c + ((e2 - e1) / ((η:ℂ) * c ^ 2) - e1 / c) + 0 +
        (e4 / c + (e3 - e4) / ((η:ℂ) * c ^ 2)) + (1 - e4) / c =
        (e2 - e1 + (e3 - e4)) / ((η:ℂ) * c ^ 2) := by field_simp [hc_ne, hηC]; ring
    rw [hcancel, norm_div]
    have hexp_norm : ∀ y : ℝ, ‖Complex.exp (c * (y:ℂ))‖ = 1 := fun y => by
      dsimp [c]; rw [show -(2 * Real.pi * Complex.I * (n:ℂ)) * (y:ℂ) = ((-(2 * Real.pi * (n:ℝ) * y):ℝ):ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hnum : ‖e2 - e1 + (e3 - e4)‖ <= 4 := by
      calc _ <= ‖e2 - e1‖ + ‖e3 - e4‖ := norm_add_le _ _
        _ <= (‖e2‖ + ‖e1‖) + (‖e3‖ + ‖e4‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
        _ = 4 := by
          rw [show ‖e1‖ = 1 from hexp_norm w, show ‖e2‖ = 1 from hexp_norm (w + η),
            show ‖e3‖ = 1 from hexp_norm (1 - w - η), show ‖e4‖ = 1 from hexp_norm (1 - w)]; norm_num
    have hden : ‖(η:ℂ) * c ^ 2‖ = 4 * Real.pi ^ 2 * η * |(n:ℝ)| ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      dsimp [c]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]; ring
    rw [hden]
    have hden_pos : 0 < 4 * Real.pi ^ 2 * η * |(n:ℝ)| ^ 2 := by
      have : (0:ℝ) < |(n:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn); positivity
    calc ‖e2 - e1 + (e3 - e4)‖ / (4 * Real.pi ^ 2 * η * |(n:ℝ)| ^ 2)
        <= 4 / (4 * Real.pi ^ 2 * η * |(n:ℝ)| ^ 2) := div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 1 / (Real.pi ^ 2 * η * |(n:ℝ)| ^ 2) := by
          have : (0:ℝ) < |(n:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
          field_simp [Real.pi_ne_zero, hη.ne', this.ne']
  have hsum_norm : Summable (fun n : ℤ => ‖fourierCoeff fCircle n‖) := by
    have hnat : Summable (fun k : ℕ => 1 / (Real.pi ^ 2 * η * (k:ℝ) ^ 2)) := by
      have h1 := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).mul_left (1 / (Real.pi ^ 2 * η))
      refine h1.congr fun k => ?_
      by_cases hk : k = 0
      · simp [hk]
      · field_simp [Real.pi_ne_zero, hη.ne', Nat.cast_ne_zero.mpr hk]
    have hint : Summable (fun n : ℤ => 1 / (Real.pi ^ 2 * η * |(n:ℝ)| ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat.congr (fun k => by simp), hnat.congr (fun k => by simp)⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hint.add (summable_of_ne_finset_zero (s := {0}) (f := fun n => if n = 0 then 1 else 0) (by simp)))
    intro n
    by_cases hn : n = 0
    · subst hn; simp [hnorm_le_one 0]
    · simp only [hn, ↓reduceIte, add_zero]; exact hcn_bound n hn
  have hsum_coeff : Summable (fourierCoeff fCircle) := Summable.of_norm hsum_norm
  have htail_exists : ∃ H : ℕ, ∑' n : ((Icc (-(H:ℤ)) (H:ℤ) : Set ℤ)ᶜ : Set ℤ),
      ‖fourierCoeff fCircle n‖ <= ε := by
    have hmet := (Metric.tendsto_atTop.mp (hsum_norm.hasSum)) ε hε
    rcases hmet with ⟨S, hS⟩
    set H := S.sup (fun n => n.natAbs)
    refine ⟨H, ?_⟩
    have hsub : S ⊆ Icc (-(H:ℤ)) (H:ℤ) := by
      intro n hn
      have hle : n.natAbs <= H := le_sup (f := fun m : ℤ => m.natAbs) hn
      rw [mem_Icc]; omega
    have hdist := hS (Icc (-(H:ℤ)) (H:ℤ)) hsub
    rw [dist_eq, abs_of_nonpos] at hdist
    · have hadd := hsum_norm.sum_add_tsum_compl (s := Icc (-(H:ℤ)) (H:ℤ))
      linarith
    · rw [sub_nonpos]
      exact hsum_norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  rcases htail_exists with ⟨H, hH⟩
  refine ⟨H, fourierCoeff fCircle, hc0, hnorm_le_one, ?_⟩
  intro x
  have hpt : HasSum (fun n : ℤ => fourierCoeff fCircle n * eChar ((n:ℝ) * x))
      ((bump w η x:ℝ):ℂ) := by
    have hs := has_pointwise_sum_fourier_series_of_summable hsum_coeff (x : AddCircle (1:ℝ))
    rw [hf_eval x] at hs
    refine hs.congr_fun fun n => ?_
    rw [smul_eq_mul, fourier_coe_apply]
    unfold eChar; congr 2; push_cast; ring
  have hsum_term : Summable (fun n : ℤ => fourierCoeff fCircle n * eChar ((n:ℝ) * x)) :=
    hpt.summable
  have hsplit := hsum_term.sum_add_tsum_compl (s := Icc (-(H:ℤ)) (H:ℤ))
  rw [hpt.tsum_eq] at hsplit
  have hdiff : ((bump w η x:ℝ):ℂ) -
      ∑ n ∈ Icc (-(H:ℤ)) (H:ℤ), fourierCoeff fCircle n * eChar ((n:ℝ) * x) =
      ∑' n : ((Icc (-(H:ℤ)) (H:ℤ) : Set ℤ)ᶜ : Set ℤ),
        fourierCoeff fCircle n * eChar ((n:ℝ) * x) := by
    rw [← hsplit]; ring
  rw [hdiff]
  have hnorm_sum : Summable (fun n : ((Icc (-(H:ℤ)) (H:ℤ) : Set ℤ)ᶜ : Set ℤ) =>
      ‖fourierCoeff fCircle n * eChar ((n:ℝ) * x)‖) := by
    refine (hsum_norm.subtype _).congr fun n => ?_
    rw [norm_mul, norm_eChar, mul_one]; rfl
  calc ‖∑' n : ((Icc (-(H:ℤ)) (H:ℤ) : Set ℤ)ᶜ : Set ℤ),
        fourierCoeff fCircle n * eChar ((n:ℝ) * x)‖
     <= ∑' n : ((Icc (-(H:ℤ)) (H:ℤ) : Set ℤ)ᶜ : Set ℤ),
        ‖fourierCoeff fCircle n * eChar ((n:ℝ) * x)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ((Icc (-(H:ℤ)) (H:ℤ) : Set ℤ)ᶜ : Set ℤ), ‖fourierCoeff fCircle n‖ := by
        congr 1; ext n; rw [norm_mul, norm_eChar, mul_one]
    _ <= ε := hH
lemma norm_prod_sub_prod_le {k : ℕ} {a b : Fin k -> ℂ} {M ε : ℝ}
    (hM : 0 <= M) (ha : ∀ u, ‖a u‖ <= M) (hb : ∀ u, ‖b u‖ <= M) (hab : ∀ u, ‖a u - b u‖ <= ε) :
    ‖∏ u : Fin k, a u - ∏ u : Fin k, b u‖ <= (k:ℝ) * M ^ (k - 1) * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * (∏ i : Fin k, a i.succ) - b 0 * (∏ i : Fin k, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin k, a i.succ) + b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ) := by
      ring
    rw [hsplit]
    have hprod_a : ‖∏ i : Fin k, a i.succ‖ <= M ^ k := by
      calc ‖∏ i : Fin k, a i.succ‖ <= ∏ i : Fin k, ‖a i.succ‖ := norm_prod_le _ _
        _ <= ∏ _i : Fin k, M := prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ha i.succ)
        _ = M ^ k := by simp
    have hih := ih (a := fun i => a i.succ) (b := fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hab i.succ)
    have hε0 : 0 <= ε := le_trans (norm_nonneg (a 0 - b 0)) (hab 0)
    calc ‖(a 0 - b 0) * (∏ i : Fin k, a i.succ) + b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ)‖
       <= ‖a 0 - b 0‖ * ‖∏ i : Fin k, a i.succ‖ + ‖b 0‖ * ‖∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ <= ε * M ^ k + M * ((k:ℝ) * M ^ (k - 1) * ε) := by
          apply add_le_add
          · exact mul_le_mul (hab 0) hprod_a (norm_nonneg _) hε0
          · exact mul_le_mul (hb 0) hih (norm_nonneg _) hM
      _ = ((k + 1:ℕ):ℝ) * M ^ k * ε := by
          cases k with
          | zero => simp
          | succ k =>
            push_cast
            have : M * ((k + 1:ℝ) * M ^ k * ε) = (k + 1:ℝ) * M ^ (k + 1) * ε := by
              rw [pow_succ]; ring
            linarith
lemma leadingCoeff_pos_of_natDegree_pos {p : Polynomial ℕ} (hp : 0 < p.natDegree) :
    0 < p.leadingCoeff :=
  Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr (fun h => by rw [h] at hp; simp at hp))
lemma poly_eval_strictMono {p : Polynomial ℕ} (hp : 0 < p.natDegree) :
    StrictMono (fun n : ℕ => p.eval n) := by
  intro a b hab
  dsimp only
  rw [eval_eq_sum_range, eval_eq_sum_range]
  apply sum_lt_sum
  · intro i _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hab) i)
  · refine ⟨p.natDegree, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    have hlc : 0 < p.coeff p.natDegree := leadingCoeff_pos_of_natDegree_pos hp
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab (by omega)) hlc
lemma poly_le_eval {p : Polynomial ℕ} (hp : 0 < p.natDegree) (n:ℕ) : n <= p.eval n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt := poly_eval_strictMono hp (show n < n + 1 by omega)
    dsimp only at hlt; omega
lemma poly_eval_ge_lead {p : Polynomial ℕ} (n:ℕ) :
    p.leadingCoeff * n ^ p.natDegree <= p.eval n := by
  rw [eval_eq_sum_range]
  have hmem : p.natDegree ∈ range (p.natDegree + 1) := mem_range.mpr (Nat.lt_succ_self _)
  exact single_le_sum (f := fun i => p.coeff i * n ^ i) (fun _ _ => Nat.zero_le _) hmem
lemma poly_eval_le_asymp {p : Polynomial ℕ} (hp : 0 < p.natDegree) :
    ∃ n0 : ℕ, ∀ n ≥ n0,
      ((p.eval n:ℕ):ℝ) <= (3 / 2:ℝ) * (p.leadingCoeff:ℝ) * (n:ℝ) ^ p.natDegree := by
  set S := ∑ i ∈ range p.natDegree, p.coeff i
  refine ⟨2 * S + 1, ?_⟩
  intro n hn
  rw [eval_eq_sum_range, sum_range_succ]
  push_cast
  have hlead_ge1 : (1:ℝ) <= (p.leadingCoeff:ℝ) := by
    exact_mod_cast leadingCoeff_pos_of_natDegree_pos hp
  have hn1 : 1 <= n := by omega
  have htail : ∑ i ∈ range p.natDegree, (p.coeff i:ℝ) * (n:ℝ) ^ i ≤
      (S:ℝ) * (n:ℝ) ^ (p.natDegree - 1) := by
    calc ∑ i ∈ range p.natDegree, (p.coeff i:ℝ) * (n:ℝ) ^ i
       <= ∑ i ∈ range p.natDegree, (p.coeff i:ℝ) * (n:ℝ) ^ (p.natDegree - 1) := by
          apply sum_le_sum
          intro i hi
          have hi' : i <= p.natDegree - 1 := by have := mem_range.mp hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn1) hi') (Nat.cast_nonneg _)
      _ = (S:ℝ) * (n:ℝ) ^ (p.natDegree - 1) := by
          rw [← sum_mul]; dsimp [S]; push_cast; rfl
  have hnd : (n:ℝ) ^ p.natDegree = (n:ℝ) * (n:ℝ) ^ (p.natDegree - 1) := by
    cases h : p.natDegree with
    | zero => omega
    | succ k => simp [pow_succ']
  have hSn : (S:ℝ) <= (1 / 2:ℝ) * (p.leadingCoeff:ℝ) * (n:ℝ) := by
    have h1 : (2:ℝ) * (S:ℝ) <= (n:ℝ) := by exact_mod_cast (by omega : 2 * S <= n)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htail2 : (S:ℝ) * (n:ℝ) ^ (p.natDegree - 1) ≤
      (1 / 2:ℝ) * (p.leadingCoeff:ℝ) * (n:ℝ) ^ p.natDegree := by
    rw [hnd]
    calc (S:ℝ) * (n:ℝ) ^ (p.natDegree - 1)
       <= ((1 / 2:ℝ) * (p.leadingCoeff:ℝ) * (n:ℝ)) * (n:ℝ) ^ (p.natDegree - 1) :=
          mul_le_mul_of_nonneg_right hSn (by positivity)
      _ = (1 / 2:ℝ) * (p.leadingCoeff:ℝ) * ((n:ℝ) * (n:ℝ) ^ (p.natDegree - 1)) := by ring
  change (∑ x ∈ range p.natDegree, (p.coeff x:ℝ) * (n:ℝ) ^ x) +
      (p.leadingCoeff:ℝ) * (n:ℝ) ^ p.natDegree <= _
  linarith
def nBlock (p : Polynomial ℕ) (L:ℕ) : ℕ :=
  ((range (champStart L + 1)).filter (fun n => p.eval n < champStart L)).card
lemma lt_nBlock_iff {p : Polynomial ℕ} (hp : 0 < p.natDegree) (L n:ℕ) :
    n < nBlock p L ↔ p.eval n < champStart L := by
  set F := (range (champStart L + 1)).filter (fun x => p.eval x < champStart L)
  have hdown : ∀ a b, a < b -> b ∈ F -> a ∈ F := by
    intro a b hab hb
    rw [mem_filter, mem_range] at hb ⊢
    exact ⟨by omega, lt_trans (poly_eval_strictMono hp hab) hb.2⟩
  have hF_eq : F = range F.card := by
    by_contra hne
    have hsub : F ⊆ range F.card -> F = range F.card := fun hs =>
      eq_of_subset_of_card_le hs (by simp)
    have hnot : ¬ (F ⊆ range F.card) := fun hs => hne (hsub hs)
    rw [not_subset] at hnot
    rcases hnot with ⟨b, hbF, hbnot⟩
    have hb_ge : F.card <= b := by simpa [mem_range] using hbnot
    have hr_sub : range (b + 1) ⊆ F := by
      intro x hx
      have hx' : x <= b := by have := mem_range.mp hx; omega
      rcases eq_or_lt_of_le hx' with rfl | hlt
      · exact hbF
      · exact hdown x b hlt hbF
    have hcard := card_le_card hr_sub
    rw [card_range] at hcard
    omega
  change n < F.card ↔ p.eval n < champStart L
  rw [← mem_range, <- hF_eq, mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have hle : n <= p.eval n := poly_le_eval hp n
    exact ⟨by omega, h⟩
lemma nBlock_le_iff {p : Polynomial ℕ} (hp : 0 < p.natDegree) (L n:ℕ) :
    nBlock p L <= n ↔ champStart L <= p.eval n := by
  rw [← not_lt, lt_nBlock_iff hp, not_lt]
lemma nBlock_mono {p : Polynomial ℕ} (hp : 0 < p.natDegree) {L : ℕ} (hL : 2 <= L) :
    nBlock p L <= nBlock p (L + 1) := by
  by_contra hlt
  push Not at hlt
  have h1 := (lt_nBlock_iff hp L (nBlock p (L + 1))).mp hlt
  have h2 := (nBlock_le_iff hp (L + 1) (nBlock p (L + 1))).mp le_rfl
  rw [champStart_succ L hL] at h2
  omega
lemma nBlock_growth_deg1 {p : Polynomial ℕ} (hp : 0 < p.natDegree) (hd1 : p.natDegree = 1)
    {L : ℕ} (hL4 : 4 <= L) (hL_cd : 2 * p.leadingCoeff + 20 <= L)
    (ha_2 : 2 <= nBlock p L) :
    (1 / (8 * (p.leadingCoeff:ℝ))) * (L:ℝ) * (2:ℝ) ^ L <=
      ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) := by
  set cd := p.leadingCoeff
  set a := nBlock p L
  set b := nBlock p (L + 1)
  have hcd_pos : 0 < cd := leadingCoeff_pos_of_natDegree_pos hp
  have hcd_r : (0:ℝ) < cd := Nat.cast_pos.mpr hcd_pos
  have hab : a <= b := nBlock_mono hp (by omega)
  have hp_lin : ∀ n, p.eval n = cd * n + p.coeff 0 := by
    intro n
    rw [eval_eq_sum_range, hd1]
    simp [sum_range_succ, cd, leadingCoeff, hd1]
    ring
  have hpb_eq := hp_lin b
  have hpa1_eq := hp_lin (a - 1)
  have h1 : champStart (L + 1) <= p.eval b := (nBlock_le_iff hp (L + 1) b).mp le_rfl
  have h2 : p.eval (a - 1) < champStart L := (lt_nBlock_iff hp L (a - 1)).mp (by omega)
  have hdiff_nat : L * 2 ^ (L - 1) < cd * (b - a + 1) := by
    have hsucc := champStart_succ L (by omega)
    have hba1 : b - (a - 1) = b - a + 1 := by omega
    have hsub_eq : cd * (b - (a - 1)) = p.eval b - p.eval (a - 1) := by
      rw [hpb_eq, hpa1_eq, Nat.add_sub_add_right, <- Nat.mul_sub_left_distrib]
    rw [hba1] at hsub_eq
    omega
  have h2L_eq : (2:ℝ) ^ L = 2 * (2:ℝ) ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  have hcd_small : (cd:ℝ) <= (1 / 4:ℝ) * (L:ℝ) * (2:ℝ) ^ (L - 1) := by
    have h1 : 4 * cd <= L * 2 ^ (L - 1) := by
      have : 4 <= 2 ^ (L - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ <= 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h2 : (4 * cd:ℝ) <= (L:ℝ) * (2:ℝ) ^ (L - 1) := by exact_mod_cast h1
    linarith
  have hdiff_r : (L:ℝ) * (2:ℝ) ^ (L - 1) <= (cd:ℝ) * (((b - a:ℕ):ℝ) + 1) := by
    have : (L * 2 ^ (L - 1):ℕ) <= cd * (b - a + 1) := le_of_lt hdiff_nat
    exact_mod_cast this
  calc (1 / (8 * (cd:ℝ))) * (L:ℝ) * (2:ℝ) ^ L
      = (1 / (8 * (cd:ℝ))) * (L:ℝ) * (2 * (2:ℝ) ^ (L - 1)) := by rw [h2L_eq]
    _ = ((L:ℝ) * (2:ℝ) ^ (L - 1)) / (4 * (cd:ℝ)) := by field_simp [hcd_r.ne']; ring
    _ <= ((b - a:ℕ):ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hcd_small, hdiff_r]
lemma nBlock_growth_deg_ge2 {p : Polynomial ℕ} (hp : 0 < p.natDegree) (hd2 : 2 <= p.natDegree)
    {L : ℕ} (hL10 : 10 <= L) (hb_2 : 2 <= nBlock p (L + 1)) :
    ((nBlock p (L + 1):ℕ):ℝ) <= (2:ℝ) ^ L := by
  set d := p.natDegree
  set cd := p.leadingCoeff
  set b := nBlock p (L + 1)
  have hcd_pos : 0 < cd := leadingCoeff_pos_of_natDegree_pos hp
  have hpb1_hi : cd * (b - 1) ^ d < champStart (L + 1) := by
    have h1 : cd * (b - 1) ^ d <= p.eval (b - 1) := poly_eval_ge_lead (b - 1)
    have h2 : p.eval (b - 1) < champStart (L + 1) := (lt_nBlock_iff hp (L + 1) (b - 1)).mp (by omega)
    exact lt_of_le_of_lt h1 h2
  have hS_lt : champStart (L + 1) < (2 ^ L - 1) ^ 2 := by
    unfold champStart
    rw [show L + 1 - 2 = L - 1 by omega, show L + 1 - 1 = L by omega]
    have h2L : 2 * L + 2 <= 2 ^ L := by
      have haux : ∀ m ≥ 10, 2 * m + 2 <= 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [pow_succ]; omega
      exact haux L hL10
    have h1 : 1 <= 2 ^ L := Nat.one_le_two_pow
    have hL1 : 1 <= L := by omega
    zify [h1, hL1]
    nlinarith
  have h2L_ge2 : 2 <= 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ <= 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow_le : (2 ^ L - 1) ^ 2 <= (2 ^ L - 1) ^ d := Nat.pow_le_pow_right (by omega) hd2
  have hlt : (b - 1) ^ d < (2 ^ L - 1) ^ d := by
    have h1 : (b - 1) ^ d <= cd * (b - 1) ^ d := Nat.le_mul_of_pos_left _ hcd_pos
    omega
  have hb_le : b - 1 < 2 ^ L - 1 := by
    by_contra hge
    push Not at hge
    have : (2 ^ L - 1) ^ d <= (b - 1) ^ d := Nat.pow_le_pow_left hge d
    omega
  exact_mod_cast (show b <= 2 ^ L by omega)
lemma nBlock_growth {p : Polynomial ℕ} (hp : 0 < p.natDegree) :
    ∃ (L0:ℕ) (c_lo:ℝ), 4 <= L0 ∧ 0 < c_lo ∧
      ∀ L ≥ L0,
        nBlock p (L + 1) <= 5 * nBlock p L ∧
        c_lo * (2:ℝ) ^ ((L:ℝ) / (p.natDegree:ℝ)) <= ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) ∧
        (p.natDegree = 1 -> c_lo * (L:ℝ) * (2:ℝ) ^ L <= ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ)) ∧
        (2 <= p.natDegree -> ((nBlock p (L + 1):ℕ):ℝ) <= (2:ℝ) ^ L) := by
  set d := p.natDegree
  set cd := p.leadingCoeff
  have hd_pos : (0:ℝ) < d := Nat.cast_pos.mpr hp
  have hcd_pos : 0 < cd := leadingCoeff_pos_of_natDegree_pos hp
  have hcd_r : (0:ℝ) < cd := Nat.cast_pos.mpr hcd_pos
  rcases poly_eval_le_asymp hp with ⟨n0, hn0⟩
  have hL_reach : ∃ L1 ≥ 4, ∀ L ≥ L1, max n0 2 <= nBlock p L := by
    set B := p.eval (max n0 2) + 1
    refine ⟨max B 4, le_max_right _ _, ?_⟩
    intro L hL
    by_contra hlt
    push Not at hlt
    have h1 := (nBlock_le_iff hp L (max n0 2)).mp (le_of_lt hlt)
    have h2 : B <= champStart L := by
      unfold champStart
      have hL4 : 4 <= L := le_trans (le_max_right _ _) hL
      have hLB : B <= L := le_trans (le_max_left _ _) hL
      have hpow : L <= 2 ^ (L - 1) := by
        have := Nat.lt_two_pow_self (n := L - 1); omega
      have : 2 <= L - 2 := by omega
      nlinarith
    omega
  rcases hL_reach with ⟨L1, hL1_4, hL1⟩
  set θ:ℝ:=((4 / 3:ℝ) ^ ((1:ℝ) / (d:ℝ)) - 1) / 2
  have hθ_pos : 0 < θ := by
    have h1 : (1:ℝ) < (4 / 3:ℝ) ^ ((1:ℝ) / (d:ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    dsimp [θ]; linarith
  set c_lo:ℝ:=min (θ / (4 * (cd:ℝ) ^ ((1:ℝ) / (d:ℝ)))) (1 / (8 * (cd:ℝ)))
  have hclo_pos : 0 < c_lo := by positivity
  set K0:ℕ:=cd * (Nat.ceil (2 / θ) + 1) ^ d + 1
  set L0:ℕ:=max L1 (max (K0 + 20) (2 * cd + 20))
  refine ⟨L0, c_lo, le_trans hL1_4 (le_max_left _ _), hclo_pos, ?_⟩
  intro L hL
  have hL_L1 : L1 <= L := le_trans (le_max_left _ _) hL
  have hL_K0 : K0 + 20 <= L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_cd : 2 * cd + 20 <= L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL4 : 4 <= L := le_trans hL1_4 hL_L1
  set a := nBlock p L
  set b := nBlock p (L + 1)
  have ha_ge : max n0 2 <= a := hL1 L hL_L1
  have hab : a <= b := nBlock_mono hp (by omega)
  have ha_n0 : n0 <= a := le_trans (le_max_left _ _) ha_ge
  have ha_2 : 2 <= a := le_trans (le_max_right _ _) ha_ge
  have hb_n0 : n0 <= b := le_trans ha_n0 hab
  have hb_2 : 2 <= b := le_trans ha_2 hab
  have hS_pos : 0 < champStart L := by unfold champStart; omega
  have hS_ge_pow : 2 ^ (L - 1) <= champStart L := by
    unfold champStart
    have : 1 <= L - 2 := by omega
    nlinarith [Nat.one_le_two_pow (n := L - 1)]
  have hS_23 : 2 * champStart L <= champStart (L + 1) ∧ champStart (L + 1) <= 3 * champStart L := by
    unfold champStart
    have h2L : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      cases L with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    rw [show L + 1 - 2 = L - 1 by omega, h2L]
    set P := 2 ^ (L - 1)
    have h1 : 1 <= P := Nat.one_le_two_pow
    have hL1 : L - 1 = (L - 2) + 1 := by omega
    have hL2 : 2 <= L - 2 := by omega
    rw [hL1]; constructor <;> nlinarith
  have hpa_lo : (champStart L:ℝ) <= ((p.eval a:ℕ):ℝ) := by
    exact_mod_cast (nBlock_le_iff hp L a).mp le_rfl
  have hpa_hi : ((p.eval a:ℕ):ℝ) <= (3 / 2:ℝ) * (cd:ℝ) * (a:ℝ) ^ d := hn0 a ha_n0
  have hpa1_hi : (cd:ℝ) * ((a - 1:ℕ):ℝ) ^ d < (champStart L:ℝ) := by
    have h1 : cd * (a - 1) ^ d <= p.eval (a - 1) := poly_eval_ge_lead (a - 1)
    have h2 : p.eval (a - 1) < champStart L := (lt_nBlock_iff hp L (a - 1)).mp (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hpb_lo : (champStart (L + 1):ℝ) <= ((p.eval b:ℕ):ℝ) := by
    exact_mod_cast (nBlock_le_iff hp (L + 1) b).mp le_rfl
  have hpb_hi : ((p.eval b:ℕ):ℝ) <= (3 / 2:ℝ) * (cd:ℝ) * (b:ℝ) ^ d := hn0 b hb_n0
  have hpb1_hi : (cd:ℝ) * ((b - 1:ℕ):ℝ) ^ d < (champStart (L + 1):ℝ) := by
    have h1 : cd * (b - 1) ^ d <= p.eval (b - 1) := poly_eval_ge_lead (b - 1)
    have h2 : p.eval (b - 1) < champStart (L + 1) := (lt_nBlock_iff hp (L + 1) (b - 1)).mp (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1 : (cd:ℝ) * ((b - 1:ℕ):ℝ) ^ d < (9 / 2:ℝ) * (cd:ℝ) * (a:ℝ) ^ d := by
      have hS3 : (champStart (L + 1):ℝ) <= 3 * (champStart L:ℝ) := by exact_mod_cast hS_23.2
      linarith only [hpb1_hi, hS3, hpa_lo, hpa_hi]
    have h2 : ((b - 1:ℕ):ℝ) ^ d < (9 / 2:ℝ) * (a:ℝ) ^ d := by nlinarith only [h1, hcd_r]
    have h3 : (9 / 2:ℝ) * (a:ℝ) ^ d <= ((5 * a - 1:ℕ):ℝ) ^ d := by
      have ha_r : (2:ℝ) <= (a:ℝ) := by exact_mod_cast ha_2
      have hbase : (9 / 2:ℝ) * (a:ℝ) <= ((5 * a - 1:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have h92 : (9 / 2:ℝ) <= (9 / 2:ℝ) ^ d := by
        calc (9 / 2:ℝ) = (9 / 2:ℝ) ^ 1 := (pow_one _).symm
          _ <= (9 / 2:ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hp
      calc (9 / 2:ℝ) * (a:ℝ) ^ d <= (9 / 2:ℝ) ^ d * (a:ℝ) ^ d :=
            mul_le_mul_of_nonneg_right h92 (by positivity)
        _ = ((9 / 2:ℝ) * (a:ℝ)) ^ d := (mul_pow _ _ _).symm
        _ <= ((5 * a - 1:ℕ):ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    have h4 : ((b - 1:ℕ):ℝ) ^ d < ((5 * a - 1:ℕ):ℝ) ^ d := lt_of_lt_of_le h2 h3
    have h5 : b - 1 < 5 * a - 1 := by
      by_contra hge
      push Not at hge
      have : ((5 * a - 1:ℕ):ℝ) ^ d <= ((b - 1:ℕ):ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hge) d
      linarith
    omega
  ·
    set X:ℝ:=((champStart L:ℝ) / (cd:ℝ)) ^ ((1:ℝ) / (d:ℝ))
    have hX_pos : 0 < X := by positivity
    have ha1_le : ((a - 1:ℕ):ℝ) <= X := by
      have h1 : ((a - 1:ℕ):ℝ) ^ d <= (champStart L:ℝ) / (cd:ℝ) := by
        rw [le_div_iff₀ hcd_r]; linarith only [hpa1_hi]
      have h2 := rpow_le_rpow (by positivity) h1 (show (0:ℝ) <= 1 / (d:ℝ) by positivity)
      rwa [← rpow_natCast ((a - 1:ℕ):ℝ), <- rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hd_pos.ne', rpow_one] at h2
    have hb_ge : (4 / 3:ℝ) ^ ((1:ℝ) / (d:ℝ)) * X <= (b:ℝ) := by
      have hS2 : 2 * (champStart L:ℝ) <= (champStart (L + 1):ℝ) := by exact_mod_cast hS_23.1
      have h1 : (4 / 3:ℝ) * ((champStart L:ℝ) / (cd:ℝ)) <= (b:ℝ) ^ d := by
        rw [mul_div_assoc', div_le_iff₀ hcd_r]; linarith only [hS2, hpb_lo, hpb_hi]
      have h2 := rpow_le_rpow (by positivity) h1 (show (0:ℝ) <= 1 / (d:ℝ) by positivity)
      rw [Real.mul_rpow (by norm_num) (by positivity), <- rpow_natCast (b:ℝ),
       <- rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd_pos.ne', rpow_one] at h2
      exact h2
    have h2_le_θX : (2:ℝ) <= θ * X := by
      have hK0_le : K0 <= 2 ^ (L - 1) := by
        have h1 : K0 <= L - 1 := by omega
        exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
      have hpow_le : (((Nat.ceil (2 / θ) + 1:ℕ):ℝ)) ^ d <= (champStart L:ℝ) / (cd:ℝ) := by
        rw [le_div_iff₀ hcd_r]
        have hnat : (Nat.ceil (2 / θ) + 1) ^ d * cd <= champStart L := by
          have : cd * (Nat.ceil (2 / θ) + 1) ^ d <= K0 := by dsimp [K0]; omega
          linarith [mul_comm cd ((Nat.ceil (2 / θ) + 1) ^ d)]
        exact_mod_cast hnat
      have hroot := rpow_le_rpow (by positivity) hpow_le (show (0:ℝ) <= 1 / (d:ℝ) by positivity)
      rw [← rpow_natCast, <- rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hd_pos.ne', rpow_one] at hroot
      have hceil : 2 / θ <= ((Nat.ceil (2 / θ) + 1:ℕ):ℝ) := by
        push_cast; linarith [Nat.le_ceil (2 / θ)]
      have h2X : 2 / θ <= X := le_trans hceil hroot
      rwa [div_le_iff₀ hθ_pos, mul_comm] at h2X
    have hba_ge : θ * X <= ((b - a:ℕ):ℝ) := by
      rw [Nat.cast_sub hab]
      have ha_r : (a:ℝ) = ((a - 1:ℕ):ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hθ_eq : (4 / 3:ℝ) ^ ((1:ℝ) / (d:ℝ)) - 1 = 2 * θ := by dsimp [θ]; ring
      nlinarith only [ha1_le, hb_ge, h2_le_θX, ha_r, hθ_eq]
    have h2Ld : (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) <= 4 * (champStart L:ℝ) ^ ((1:ℝ) / (d:ℝ)) := by
      have hS_r : (2:ℝ) ^ ((L - 1:ℕ):ℝ) <= (champStart L:ℝ) := by
        rw [rpow_natCast]; exact_mod_cast hS_ge_pow
      have h1 : (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) <= 2 * (2:ℝ) ^ (((L - 1:ℕ):ℝ) / (d:ℝ)) := by
        have hL1_r : ((L - 1:ℕ):ℝ) = (L:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hL1_r, sub_div, rpow_sub (by norm_num : (0:ℝ) < 2)]
        have h2d : (2:ℝ) ^ ((1:ℝ) / (d:ℝ)) <= 2 := by
          calc (2:ℝ) ^ ((1:ℝ) / (d:ℝ)) <= (2:ℝ) ^ (1:ℝ) :=
                rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast hp) hd_pos.le)
            _ = 2 := rpow_one 2
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have hpos := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) ((L:ℝ) / (d:ℝ))
        nlinarith only [h2d, hpos]
      have h2 : (2:ℝ) ^ (((L - 1:ℕ):ℝ) / (d:ℝ)) <= (champStart L:ℝ) ^ ((1:ℝ) / (d:ℝ)) := by
        calc (2:ℝ) ^ (((L - 1:ℕ):ℝ) / (d:ℝ))
            = ((2:ℝ) ^ ((L - 1:ℕ):ℝ)) ^ ((1:ℝ) / (d:ℝ)) := by
              rw [← rpow_mul (by norm_num)]; congr 1; ring
          _ <= (champStart L:ℝ) ^ ((1:ℝ) / (d:ℝ)) :=
              rpow_le_rpow (by positivity) hS_r (by positivity)
      have h3 : (0:ℝ) <= (champStart L:ℝ) ^ ((1:ℝ) / (d:ℝ)) := by positivity
      linarith only [h1, h2, h3]
    have hX_eq : X = (champStart L:ℝ) ^ ((1:ℝ) / (d:ℝ)) / (cd:ℝ) ^ ((1:ℝ) / (d:ℝ)) :=
      Real.div_rpow (Nat.cast_nonneg _) hcd_r.le _
    calc c_lo * (2:ℝ) ^ ((L:ℝ) / (d:ℝ))
       <= (θ / (4 * (cd:ℝ) ^ ((1:ℝ) / (d:ℝ)))) * (4 * (champStart L:ℝ) ^ ((1:ℝ) / (d:ℝ))) := by
          apply mul_le_mul (min_le_left _ _) h2Ld (by positivity) (by positivity)
      _ = θ * X := by rw [hX_eq]; field_simp
      _ <= ((b - a:ℕ):ℝ) := hba_ge
  · intro hd1
    calc c_lo * (L:ℝ) * (2:ℝ) ^ L
       <= (1 / (8 * (cd:ℝ))) * (L:ℝ) * (2:ℝ) ^ L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg L)) (by positivity)
      _ <= ((b - a:ℕ):ℝ) := nBlock_growth_deg1 hp hd1 hL4 hL_cd ha_2
  · intro hd2
    exact nBlock_growth_deg_ge2 hp hd2 (by omega) hb_2
lemma exists_two_pow_mul_odd (c:ℕ) (hc : 1 <= c) :
    ∃ e c' : ℕ, c = 2 ^ e * c' ∧ Odd c' := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases heven : Even c
    · rcases heven with ⟨m, hm⟩
      have hm_pos : 1 <= m := by omega
      have hm_lt : m < c := by omega
      rcases ih m hm_lt hm_pos with ⟨e, c', hmc', hodd⟩
      refine ⟨e + 1, c', ?_, hodd⟩
      rw [pow_succ', mul_assoc, <- hmc']; omega
    · exact ⟨0, c, by simp, Nat.not_even_iff_odd.mp heven⟩
lemma tendsto_pow_mul_two_rpow_neg (m:ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ => (L:ℝ) ^ m * (2:ℝ) ^ (-c * (L:ℝ))) atTop (𝓝 0) := by
  have hr0 : (0:ℝ) <= (2:ℝ) ^ (-c) := by positivity
  have hr1 : (2:ℝ) ^ (-c) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one m hr0 hr1
  refine ht.congr fun L => ?_
  congr 1
  rw [← rpow_natCast ((2:ℝ) ^ (-c)) L, <- rpow_mul (by norm_num)]
lemma real_log_le_rpow_div {x α : ℝ} (hx : 1 <= x) (hα : 0 < α) :
    log x <= x ^ α / α := by
  have hx_pos : 0 < x := by linarith
  have h1 : log (x ^ α) <= x ^ α - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_rpow hx_pos] at h1
  rw [le_div_iff₀ hα]; linarith
lemma filter_Ico_split_mod (P : ℕ -> Prop) [DecidablePred P] {L n0 n1 : ℕ}
    (hL : 1 <= L) (hgap : L * (n0 / L + 1) <= L * (n1 / L)) :
    let t0 := n0 / L + 1
    let T := n1 / L - t0
    |(((Ico n0 n1).filter P).card:ℝ) -
      ∑ a ∈ range L, (((range T).filter (fun t => P (L * (t0 + t) + a))).card:ℝ)| ≤
      2 * (L:ℝ) := by
  intro t0 T
  have hn0_le : n0 < L * t0 := by
    have := Nat.lt_div_mul_add (a := n0) hL
    dsimp [t0]; linarith [mul_comm L (n0 / L + 1)]
  have hn1_ge : L * (n1 / L) <= n1 := by
    rw [mul_comm]; exact Nat.div_mul_le_self n1 L
  have hT_eq : L * (t0 + T) = L * (n1 / L) := by
    have : t0 <= n1 / L := Nat.le_of_mul_le_mul_left hgap hL
    dsimp [T]; congr 1; omega
  set I_mid := Ico (L * t0) (L * (n1 / L))
  have hI_mid_card : ((I_mid.filter P).card:ℝ) =
      ∑ a ∈ range L, (((range T).filter (fun t => P (L * (t0 + t) + a))).card:ℝ) := by
    have hnat : (I_mid.filter P).card =
        ∑ a ∈ range L, ((range T).filter (fun t => P (L * (t0 + t) + a))).card := by
      have hpart : I_mid.filter P =
          (range L).biUnion (fun a =>
            ((range T).filter (fun t => P (L * (t0 + t) + a))).image (fun t => L * (t0 + t) + a)) := by
        ext n
        simp only [I_mid, mem_filter, mem_Ico, mem_biUnion, mem_range, mem_image]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hP⟩
          refine ⟨n % L, Nat.mod_lt n hL, n / L - t0, ⟨?_, ?_⟩, ?_⟩
          · have h1 : n / L < n1 / L := (Nat.div_lt_iff_lt_mul hL).mpr (by linarith [mul_comm L (n1 / L)])
            have h2 : t0 <= n / L := (Nat.le_div_iff_mul_le hL).mpr (by linarith [mul_comm L t0])
            dsimp [T]; omega
          · have h1 : t0 <= n / L := (Nat.le_div_iff_mul_le hL).mpr (by linarith [mul_comm L t0])
            have h2 : L * (t0 + (n / L - t0)) + n % L = n := by
              rw [Nat.add_sub_cancel' h1]; exact Nat.div_add_mod n L
            rwa [h2]
          · have h1 : t0 <= n / L := (Nat.le_div_iff_mul_le hL).mpr (by linarith [mul_comm L t0])
            rw [Nat.add_sub_cancel' h1]; exact Nat.div_add_mod n L
        · rintro ⟨a, ha, t, ⟨ht, hP⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, hP⟩
          have ht1 : t0 + t + 1 <= n1 / L := by
            have : t0 <= n1 / L := Nat.le_of_mul_le_mul_left hgap hL
            dsimp [T] at ht; omega
          have hmul : L * (t0 + t + 1) <= L * (n1 / L) := Nat.mul_le_mul_left L ht1
          linarith [mul_add L (t0 + t) 1]
      rw [hpart, card_biUnion]
      · apply sum_congr rfl
        intro a _
        apply card_image_of_injective
        intro t1 t2 heq
        dsimp only at heq
        have : L * (t0 + t1) = L * (t0 + t2) := by omega
        have := Nat.eq_of_mul_eq_mul_left hL this
        omega
      · intro a1 ha1 a2 ha2 hne
        dsimp [Function.onFun]
        rw [disjoint_left]
        intro n hn1 hn2
        rcases mem_image.mp hn1 with ⟨t1, _, rfl⟩
        rcases mem_image.mp hn2 with ⟨t2, _, heq⟩
        have h1 : (L * (t0 + t1) + a1) % L = a1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ha1)]
        have h2 : (L * (t0 + t2) + a2) % L = a2 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ha2)]
        rw [heq] at h2; exact hne (h1.symm.trans h2)
    exact_mod_cast hnat
  rw [← hI_mid_card]
  have hsub : I_mid ⊆ Ico n0 n1 := by
    intro n hn; rw [mem_Ico] at hn ⊢; omega
  have hle : (I_mid.filter P).card <= ((Ico n0 n1).filter P).card :=
    card_le_card (filter_subset_filter P hsub)
  have hdiff : ((Ico n0 n1).filter P).card - (I_mid.filter P).card <= 2 * L := by
    have h1 : ((Ico n0 n1).filter P).card - (I_mid.filter P).card =
        (((Ico n0 n1).filter P) \ (I_mid.filter P)).card :=
      (card_sdiff_of_subset (filter_subset_filter P hsub)).symm
    rw [h1]
    have h2 : ((Ico n0 n1).filter P) \ (I_mid.filter P) ⊆
        Ico n0 (L * t0) ∪ Ico (L * (n1 / L)) n1 := by
      intro n hn
      rw [Finset.mem_sdiff, mem_filter, mem_filter] at hn
      rw [mem_union, mem_Ico, mem_Ico]
      have hnI := mem_Ico.mp hn.1.1
      by_cases hlt : n < L * t0
      · exact Or.inl ⟨hnI.1, hlt⟩
      · right
        have hge : L * (n1 / L) <= n := by
          by_contra hlt2; exact hn.2 ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hn.1.2⟩
        exact ⟨hge, hnI.2⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.card_Ico] at h3
    have hL1 : L * t0 - n0 <= L := by
      have hdiv := Nat.div_add_mod n0 L
      have hm := mul_add L (n0 / L) 1
      dsimp [t0]; omega
    have hL2 : n1 - L * (n1 / L) < L := by
      have hdiv := Nat.div_add_mod n1 L
      have hmod := Nat.mod_lt n1 hL
      omega
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
  have hcast : (((Ico n0 n1).filter P).card:ℝ) - ((I_mid.filter P).card:ℝ) =
      ((((Ico n0 n1).filter P).card - (I_mid.filter P).card:ℕ):ℝ) :=
    (Nat.cast_sub hle).symm
  rw [hcast]
  exact_mod_cast hdiff
lemma block_trim_split (P : ℕ -> Prop) [DecidablePred P] {L n0 N_end n1 k : ℕ}
    (hL : 1 <= L) (hn0 : n0 <= N_end) (hn1 : n1 <= N_end) (htrim : N_end - n1 <= k)
    (hbig : 2 * L + k < N_end - n0) :
    let t0 := n0 / L + 1
    let T := n1 / L - t0
    L * t0 <= L * (n1 / L) ∧ L * T <= N_end - n0 ∧ N_end - n0 <= L * T + (2 * L + k) ∧
    |(((Ico n0 N_end).filter P).card:ℝ) - ((N_end - n0:ℕ):ℝ) / (2:ℝ) ^ k| ≤
      |∑ a ∈ range L, ((((range T).filter (fun t => P (L * (t0 + t) + a))).card:ℝ) -
        (T:ℝ) / (2:ℝ) ^ k)| + (4 * (L:ℝ) + 2 * (k:ℝ)) := by
  intro t0 T
  have h1 : L * t0 <= n0 + L := by
    have := Nat.div_mul_le_self n0 L; dsimp [t0]; linarith [mul_comm L (n0 / L), mul_add L (n0 / L) 1]
  have h2 : n0 < L * t0 := by
    have := Nat.lt_div_mul_add (a := n0) hL; dsimp [t0]; linarith [mul_comm L (n0 / L + 1)]
  have h3 : L * (n1 / L) <= n1 := by rw [mul_comm]; exact Nat.div_mul_le_self n1 L
  have h4 : n1 < L * (n1 / L) + L := by
    have := Nat.lt_div_mul_add (a := n1) hL; linarith [mul_comm L (n1 / L)]
  have hgap : L * t0 <= L * (n1 / L) := by omega
  have ht_le : t0 <= n1 / L := Nat.le_of_mul_le_mul_left hgap hL
  have hLT : L * T = L * (n1 / L) - L * t0 := by dsimp [T]; rw [Nat.mul_sub_left_distrib]
  have hLT_le : L * T <= N_end - n0 := by omega
  have hM_le : N_end - n0 <= L * T + (2 * L + k) := by omega
  refine ⟨hgap, hLT_le, hM_le, ?_⟩
  have htrim_card : |(((Ico n0 N_end).filter P).card:ℝ) - (((Ico n0 n1).filter P).card:ℝ)| <= (k:ℝ) := by
    have hsub : Ico n0 n1 ⊆ Ico n0 N_end := fun x hx => mem_Ico.mpr ⟨(mem_Ico.mp hx).1, by have := (mem_Ico.mp hx).2; omega⟩
    have hle := card_le_card (filter_subset_filter P hsub)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)), <- Nat.cast_sub hle,
     <- card_sdiff_of_subset (filter_subset_filter P hsub)]
    have hsd : ((Ico n0 N_end).filter P \ (Ico n0 n1).filter P) ⊆ Ico n1 N_end := by
      intro x hx; rw [Finset.mem_sdiff, mem_filter, mem_filter, mem_Ico, mem_Ico] at hx; rw [mem_Ico]
      by_contra hnot; exact hx.2 ⟨⟨hx.1.1.1, by omega⟩, hx.1.2⟩
    exact_mod_cast (card_le_card hsd).trans (by rw [Nat.card_Ico]; exact htrim)
  have hsplit := filter_Ico_split_mod P hL hgap
  have h2k : (1:ℝ) <= (2:ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
  have herr_end : |((L:ℝ) * (T:ℝ)) / (2:ℝ) ^ k - ((N_end - n0:ℕ):ℝ) / (2:ℝ) ^ k| ≤
      2 * (L:ℝ) + (k:ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ k)]
    refine le_trans (div_le_self (abs_nonneg _) h2k) ?_
    have h1r : (L:ℝ) * (T:ℝ) <= ((N_end - n0:ℕ):ℝ) := by exact_mod_cast hLT_le
    have h2r : ((N_end - n0:ℕ):ℝ) <= (L:ℝ) * (T:ℝ) + (2 * (L:ℝ) + (k:ℝ)) := by exact_mod_cast hM_le
    rw [abs_le]; constructor <;> linarith
  have hsum_eq : ∑ a ∈ range L, ((((range T).filter (fun t => P (L * (t0 + t) + a))).card:ℝ) -
      (T:ℝ) / (2:ℝ) ^ k) =
      (∑ a ∈ range L, (((range T).filter (fun t => P (L * (t0 + t) + a))).card:ℝ)) -
      ((L:ℝ) * (T:ℝ)) / (2:ℝ) ^ k := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  rw [hsum_eq]
  set X1 := (((Ico n0 N_end).filter P).card:ℝ)
  set X2 := (((Ico n0 n1).filter P).card:ℝ)
  set X3 := ∑ a ∈ range L, (((range T).filter (fun t => P (L * (t0 + t) + a))).card:ℝ)
  set X4 := ((L:ℝ) * (T:ℝ)) / (2:ℝ) ^ k
  set X5 := ((N_end - n0:ℕ):ℝ) / (2:ℝ) ^ k
  have h4t : |X1 - X5| <= |X1 - X2| + |X2 - X3| + |X3 - X4| + |X4 - X5| := by
    have : X1 - X5 = (X1 - X2) + (X2 - X3) + (X3 - X4) + (X4 - X5) := by ring
    rw [this]
    linarith [abs_add_le ((X1 - X2) + (X2 - X3) + (X3 - X4)) (X4 - X5),
      abs_add_le ((X1 - X2) + (X2 - X3)) (X3 - X4), abs_add_le (X1 - X2) (X2 - X3)]
  linarith
lemma abs_card_sub_div_le {α : Type*} {s : Finset α} {T k : ℕ} (h : s.card <= T) :
    |(s.card : ℝ) - (T : ℝ) / (2 : ℝ) ^ k| <= (T : ℝ) := by
  have h1 : (s.card : ℝ) <= (T : ℝ) := by exact_mod_cast h
  have h2 : (T : ℝ) / (2 : ℝ) ^ k <= (T : ℝ) :=
    div_le_self (Nat.cast_nonneg T) (by exact_mod_cast Nat.one_le_two_pow)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.card,
    div_nonneg (Nat.cast_nonneg (α := ℝ) T) (by positivity : (0 : ℝ) <= (2 : ℝ) ^ k)]
lemma block_deg1_good_err {p : Polynomial ℕ} (hp : 0 < p.natDegree)
    {c1 e c1' k L t0 T M1 M2 a : ℕ} (hc1_pos : 1 <= c1) (hc1_eq : c1 = 2 ^ e * c1') (hodd : Odd c1')
    (hp_lin : ∀ n, p.eval n = c1 * n + p.coeff 0)
    (hL4 : 4 <= L) (_haL : a < L) (hM1_pos : 1 <= M1) (hM2_eq : M2 = c1 * k + e + 2)
    (hn0_lt : nBlock p L < L * t0)
    (hhi_t : ∀ t < T, L * (t0 + t) + a + k <= nBlock p (L + 1))
    (hp_t0_ge : champStart L <= p.eval (L * t0))
    (hr0_lo : M1 <= (c1 * a + (p.eval (L * t0) - champStart L)) % L)
    (hr0_hi : (c1 * a + (p.eval (L * t0) - champStart L)) % L < L - M2)
    (w : Fin k -> Fin 2) :
    |(((range T).filter (fun t => ∀ u : Fin k, OMA.S_mo_501598.comp p (L * (t0 + t) + a + u) = (w u:ℕ))).card:ℝ) -
      (T:ℝ) / (2:ℝ) ^ k| <= (2:ℝ) ^ (L - M1) := by
  have hLpos : 1 <= L := by omega
  set s0 := p.eval (L * t0) - champStart L
  set r0 := (c1 * a + s0) % L
  set q0 := (p.eval (L * t0 + a) - champStart L) / L
  have hpa_eq : p.eval (L * t0 + a) - champStart L = c1 * a + s0 := by
    rw [hp_lin (L * t0 + a), mul_add]
    dsimp [s0]; rw [hp_lin (L * t0)] at hp_t0_ge ⊢; omega
  have hidx_eq : ∀ t ∈ range T, ∀ u : Fin k,
      OMA.S_mo_501598.comp p (L * (t0 + t) + a + u) =
        ((q0 + c1 * t) / 2 ^ (L - 1 - (r0 + c1 * (u:ℕ)))) % 2 := by
    intro t ht u
    have htT : t < T := mem_range.mp ht
    have hn_lo : nBlock p L <= L * (t0 + t) + a + u := by
      have := Nat.mul_le_mul_left L (Nat.le_add_right t0 t); omega
    have hn_hi : L * (t0 + t) + a + u < nBlock p (L + 1) := by
      have := hhi_t t htT; have := u.isLt; omega
    have hp_lo : champStart L <= p.eval (L * (t0 + t) + a + u) := (nBlock_le_iff hp L _).mp hn_lo
    have hp_hi : p.eval (L * (t0 + t) + a + u) < champStart (L + 1) := (lt_nBlock_iff hp (L + 1) _).mp hn_hi
    have hsub_eq : p.eval (L * (t0 + t) + a + u) - champStart L =
        L * (q0 + c1 * t) + (r0 + c1 * (u:ℕ)) := by
      have hdiv := Nat.div_add_mod (c1 * a + s0) L
      have hq0_eq : q0 = (c1 * a + s0) / L := by dsimp [q0]; rw [hpa_eq]
      rw [hp_lin (L * (t0 + t) + a + u)]
      have h1 : p.eval (L * t0 + a) = c1 * (L * t0 + a) + p.coeff 0 := hp_lin _
      have h2 : champStart L <= p.eval (L * t0 + a) := by
        have : p.eval (L * t0) <= p.eval (L * t0 + a) := (poly_eval_strictMono hp).monotone (by omega)
        omega
      have h3 : c1 * (L * (t0 + t) + a + u) + p.coeff 0 - champStart L =
          (p.eval (L * t0 + a) - champStart L) + L * (c1 * t) + c1 * (u:ℕ) := by
        have hm : c1 * (L * (t0 + t) + a + u) = c1 * (L * t0 + a) + L * (c1 * t) + c1 * (u:ℕ) := by ring
        rw [hm, h1] at *; omega
      rw [h3, hpa_eq, <- hdiv, <- hq0_eq]; dsimp [r0]; ring
    have hru_lt : r0 + c1 * (u:ℕ) < L := by
      have : c1 * (u:ℕ) <= c1 * k := Nat.mul_le_mul_left c1 (le_of_lt u.isLt)
      omega
    have hru_pos : 1 <= r0 + c1 * (u:ℕ) := by omega
    have hmod_eq : (p.eval (L * (t0 + t) + a + u) - champStart L) % L = r0 + c1 * (u:ℕ) := by
      rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hru_lt]
    have hdiv_eq : (p.eval (L * (t0 + t) + a + u) - champStart L) / L = q0 + c1 * t := by
      rw [hsub_eq, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hru_lt, add_zero]
    unfold OMA.S_mo_501598.comp
    rw [champ_eq_of_mem_block_r_pos (by omega) hp_lo hp_hi (by rw [hmod_eq]; exact hru_pos)]
    rw [hdiv_eq, hmod_eq]
  have hfilt_eq : (range T).filter (fun t => ∀ u : Fin k, OMA.S_mo_501598.comp p (L * (t0 + t) + a + u) = (w u:ℕ)) =
      (range T).filter (fun t => ∀ u : Fin k,
        ((q0 + c1 * t) / 2 ^ (L - 1 - (r0 + c1 * (u:ℕ)))) % 2 = (w u:ℕ)) := by
    ext t; simp only [mem_filter, and_congr_right_iff]
    intro ht; exact forall_congr' (fun u => by rw [hidx_eq t ht u])
  rw [hfilt_eq]
  set idx : Fin k -> ℕ := fun u => L - 1 - (r0 + c1 * (u:ℕ))
  have hinj : Function.Injective idx := by
    intro u v huv; dsimp [idx] at huv
    have hu : r0 + c1 * (u:ℕ) < L := by have := Nat.mul_le_mul_left c1 (le_of_lt u.isLt); omega
    have hv : r0 + c1 * (v:ℕ) < L := by have := Nat.mul_le_mul_left c1 (le_of_lt v.isLt); omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hc1_pos (by omega))
  have hge : ∀ u : Fin k, e <= idx u := by
    intro u; have := Nat.mul_le_mul_left c1 (le_of_lt u.isLt); dsimp [idx]; omega
  have hlt : ∀ u : Fin k, idx u < L - M1 := by intro u; dsimp [idx]; omega
  have happ := card_bits_arith_prog_approx (T := T) (q0 := q0) hc1_eq hodd idx hinj hge hlt w
  calc _ <= (2:ℝ) ^ (L - M1 - e) := happ
    _ <= (2:ℝ) ^ (L - M1) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
lemma block_equidist_deg1 {p : Polynomial ℕ} (hp1 : p.natDegree = 1) (k:ℕ) (hk : 1 <= k)
    (w : Fin k -> Fin 2) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ L1 : ℕ, 4 <= L1 ∧ ∀ L ≥ L1, ∀ N_end : ℕ,
      nBlock p L <= N_end -> N_end <= nBlock p (L + 1) →
      ρ * ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) <= ((N_end - nBlock p L:ℕ):ℝ) →
      |(((Ico (nBlock p L) N_end).filter
          (fun n => ∀ u : Fin k, OMA.S_mo_501598.comp p (n + u) = (w u:ℕ))).card:ℝ) -
        ((N_end - nBlock p L:ℕ):ℝ) / (2:ℝ) ^ k| <= ε * ((N_end - nBlock p L:ℕ):ℝ) := by
  have hp : 0 < p.natDegree := by omega
  set c1 := p.leadingCoeff
  have hc1_pos : 1 <= c1 := leadingCoeff_pos_of_natDegree_pos hp
  rcases exists_two_pow_mul_odd c1 hc1_pos with ⟨e, c1', hc1_eq, hodd⟩
  have hp_lin : ∀ n, p.eval n = c1 * n + p.coeff 0 := by
    intro n
    rw [eval_eq_sum_range, hp1]
    simp [sum_range_succ, c1, leadingCoeff, hp1]; ring
  rcases nBlock_growth hp with ⟨L0, c_lo, hL0_4, hclo_pos, hgrowth⟩
  set δ:ℝ:=min (1 / 4) (ε / (16 * ((c1 + 1:ℕ):ℝ)))
  have hδ_pos : 0 < δ := by positivity
  have htend_exp := tendsto_pow_mul_two_rpow_neg 0 hδ_pos
  have hL_exp : ∃ L_e : ℕ, ∀ L ≥ L_e,
      (2:ℝ) ^ (-δ * (L:ℝ)) <= (ε / 16) * (ρ * c_lo / 4) := by
    have hmet := (Metric.tendsto_atTop.mp htend_exp) ((ε / 16) * (ρ * c_lo / 4)) (by positivity)
    rcases hmet with ⟨L_e, hLe⟩
    refine ⟨L_e, fun L hL => ?_⟩
    have := hLe L hL
    simp only [pow_zero, one_mul, dist_eq, sub_zero, abs_of_pos (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)] at this
    exact le_of_lt this
  rcases hL_exp with ⟨L_e, hLe⟩
  have htend_inv : ∃ L_i : ℕ, 10 <= L_i ∧ ∀ L ≥ L_i,
      ((c1 + 1:ℕ):ℝ) * ((c1 * k + e + 4:ℕ):ℝ) <= (ε / 16) * (L:ℝ) ∧
      (4 * (L:ℝ) + (k:ℝ)) <= (ε / 8) * (ρ * c_lo * (L:ℝ) * (2:ℝ) ^ L) ∧
      (4 * (L:ℝ) + (k:ℝ)) <= (1 / 2:ℝ) * (ρ * c_lo * (L:ℝ) * (2:ℝ) ^ L) ∧
      (c1 * k + e + 4:ℕ) + Nat.floor (δ * (L:ℝ)) + 2 < L := by
    have ht0 := tendsto_pow_mul_two_rpow_neg 0 (show (0:ℝ) < 1 by norm_num)
    have h1 := (Metric.tendsto_atTop.mp ht0) (min (ε / 8) (1 / 2) * (ρ * c_lo) / (4 + (k:ℝ))) (by positivity)
    rcases h1 with ⟨L_a, hLa⟩
    set L_b := Nat.ceil (((c1 + 1:ℕ):ℝ) * ((c1 * k + e + 4:ℕ):ℝ) / (ε / 16)) + 1
    set L_c := 4 * (c1 * k + e + 10) + 10
    refine ⟨max 10 (max L_a (max L_b L_c)), le_max_left _ _, fun L hL => ?_⟩
    have hL10 : 10 <= L := le_trans (le_max_left _ _) hL
    have hLa' : L_a <= L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hLb' : L_b <= L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
    have hLc' : L_c <= L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
    have h2neg : (2:ℝ) ^ (-(L:ℝ)) <= min (ε / 8) (1 / 2) * (ρ * c_lo) / (4 + (k:ℝ)) := by
      have := hLa L hLa'
      simp only [pow_zero, one_mul, neg_mul, dist_eq, sub_zero,
        abs_of_pos (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)] at this
      exact le_of_lt this
    have hbound : 4 * (L:ℝ) + (k:ℝ) <= min (ε / 8) (1 / 2) * (ρ * c_lo * (L:ℝ) * (2:ℝ) ^ L) := by
      have hLk : 4 * (L:ℝ) + (k:ℝ) <= (4 + (k:ℝ)) * (L:ℝ) := by
        have hL1 : (1:ℝ) <= (L:ℝ) := by exact_mod_cast (by omega : 1 <= L)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h2eq : (2:ℝ) ^ (-(L:ℝ)) = ((2:ℝ) ^ L)⁻¹ := by
        rw [rpow_neg (by norm_num), rpow_natCast]
      rw [h2eq, le_div_iff₀ (by positivity)] at h2neg
      have hmul := mul_le_mul_of_nonneg_right h2neg (show (0:ℝ) <= (2:ℝ) ^ L by positivity)
      have h2ne : (2:ℝ) ^ L ≠ 0 := by positivity
      have hsimp : ((2:ℝ) ^ L)⁻¹ * (4 + (k:ℝ)) * (2:ℝ) ^ L = 4 + (k:ℝ) := by field_simp [h2ne]
      rw [hsimp] at hmul
      have hmulL := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg L)
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : ((c1 + 1:ℕ):ℝ) * ((c1 * k + e + 4:ℕ):ℝ) / (ε / 16) <= (L:ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_b] at hLb'; omega))
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    · exact le_trans hbound (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    · exact le_trans hbound (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    · have hfl : (Nat.floor (δ * (L:ℝ)):ℝ) <= (1 / 4:ℝ) * (L:ℝ) := by
        calc (Nat.floor (δ * (L:ℝ)):ℝ) <= δ * (L:ℝ) := Nat.floor_le (by positivity)
          _ <= (1 / 4:ℝ) * (L:ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg L)
      have hfl_nat : 4 * Nat.floor (δ * (L:ℝ)) <= L := by
        have : (4:ℝ) * (Nat.floor (δ * (L:ℝ)):ℝ) <= (L:ℝ) := by linarith
        exact_mod_cast this
      omega
  rcases htend_inv with ⟨L_i, hLi_10, hLi⟩
  refine ⟨max L0 (max L_e L_i), le_trans hL0_4 (le_max_left _ _), ?_⟩
  intro L hL N_end hlo hhi hsubst
  have hL_L0 : L0 <= L := le_trans (le_max_left _ _) hL
  have hL_Le : L_e <= L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_Li : L_i <= L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL4 : 4 <= L := le_trans hL0_4 hL_L0
  have hLpos : 1 <= L := by omega
  have hgrow := hgrowth L hL_L0
  have hblock_lo : c_lo * (L:ℝ) * (2:ℝ) ^ L <= ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) :=
    hgrow.2.2.1 hp1
  set n0 := nBlock p L
  set M_len := N_end - n0
  have hM_ge : ρ * c_lo * (L:ℝ) * (2:ℝ) ^ L <= (M_len:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hblock_lo hρ.le
    dsimp [M_len, n0]; linarith
  have hLi_L := hLi L hL_Li
  set Pred : ℕ -> Prop := fun n => ∀ u : Fin k, OMA.S_mo_501598.comp p (n + u) = (w u:ℕ)
  set n1 := min N_end (nBlock p (L + 1) - k)
  set t0 := n0 / L + 1
  set t1 := n1 / L
  set T := t1 - t0
  have hgap_r : 4 * (L:ℝ) + (k:ℝ) <= (1 / 2:ℝ) * (M_len:ℝ) := le_trans hLi_L.2.2.1 (by nlinarith)
  have hM_gt : 2 * L + k < M_len := by
    have : (2 * L + k:ℝ) < (M_len:ℝ) := by linarith [show (0:ℝ) < (L:ℝ) by positivity]
    exact_mod_cast this
  rcases block_trim_split Pred (n1 := n1) hLpos hlo (min_le_left _ _) (by dsimp [n1]; omega) hM_gt with
    ⟨hgap, hLT_le_nat, hM_le_nat, htrim_err⟩
  have hT_ge : (ρ * c_lo / 2) * (2:ℝ) ^ L <= (T:ℝ) := by
    have h4 : (M_len:ℝ) <= (L:ℝ) * (T:ℝ) + (2 * (L:ℝ) + (k:ℝ)) := by exact_mod_cast hM_le_nat
    have hLpos_r : (0:ℝ) < (L:ℝ) := Nat.cast_pos.mpr hLpos
    rw [← mul_le_mul_iff_right₀ hLpos_r]; nlinarith
  set M1 := Nat.floor (δ * (L:ℝ)) + 1
  set M2 := c1 * k + e + 2
  set s0 := p.eval (L * t0) - champStart L
  have hp_t0_ge : champStart L <= p.eval (L * t0) := by
    have : n0 <= L * t0 := by
      have := Nat.lt_div_mul_add (a := n0) hLpos
      dsimp [t0]; linarith [mul_comm L (n0 / L + 1)]
    exact (nBlock_le_iff hp L (L * t0)).mp this
  set GoodA := (range L).filter (fun a => M1 <= (c1 * a + s0) % L ∧ (c1 * a + s0) % L < L - M2)
  set BadA := (range L).filter (fun a => ¬ (M1 <= (c1 * a + s0) % L ∧ (c1 * a + s0) % L < L - M2))
  have hBad_card : (BadA.card:ℝ) <= (ε / 8) * (L:ℝ) := by
    have hsub : BadA ⊆ (range L).filter (fun a => (c1 * a + s0) % L < M1 ∨ L - M2 <= (c1 * a + s0) % L) := by
      intro a ha; rw [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
    have h1 := (card_le_card hsub).trans (card_linear_congr_bad hLpos hc1_pos)
    have h1r : (BadA.card:ℝ) <= ((c1 + 1:ℕ):ℝ) * ((M1:ℝ) + (M2:ℝ)) := by exact_mod_cast h1
    have hM1_le : (M1:ℝ) <= δ * (L:ℝ) + 1 := by
      dsimp [M1]; push_cast; linarith [Nat.floor_le (show 0 <= δ * (L:ℝ) by positivity)]
    have hδ_mul : ((c1 + 1:ℕ):ℝ) * (δ * (L:ℝ)) <= (ε / 16) * (L:ℝ) := by
      have hδ2 : δ <= ε / (16 * ((c1 + 1:ℕ):ℝ)) := min_le_right _ _
      have hc1_pos_r : (0:ℝ) < ((c1 + 1:ℕ):ℝ) := by positivity
      have : ((c1 + 1:ℕ):ℝ) * δ <= ε / 16 := by
        calc ((c1 + 1:ℕ):ℝ) * δ <= ((c1 + 1:ℕ):ℝ) * (ε / (16 * ((c1 + 1:ℕ):ℝ))) :=
              mul_le_mul_of_nonneg_left hδ2 hc1_pos_r.le
          _ = ε / 16 := by field_simp [hc1_pos_r.ne']
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg L)
    have hM2_le : ((c1 + 1:ℕ):ℝ) * (1 + (M2:ℝ)) <= (ε / 16) * (L:ℝ) := by
      have hlt : 1 + M2 <= c1 * k + e + 4 := by dsimp [M2]; omega
      have hr : 1 + (M2:ℝ) <= ((c1 * k + e + 4:ℕ):ℝ) := by exact_mod_cast hlt
      exact le_trans (mul_le_mul_of_nonneg_left hr (by positivity)) hLi_L.1
    nlinarith only [h1r, hM1_le, hδ_mul, hM2_le, Nat.cast_nonneg (α := ℝ) (c1 + 1)]
  have hGood_err : ∀ a ∈ GoodA,
      |(((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) -
        (T:ℝ) / (2:ℝ) ^ k| <= (2:ℝ) ^ (L - M1) := by
    intro a ha
    rw [mem_filter] at ha
    have haL : a < L := mem_range.mp ha.1
    have hn0_lt : n0 < L * t0 := by
      have := Nat.lt_div_mul_add (a := n0) hLpos
      dsimp [t0]; linarith [mul_comm L (n0 / L + 1)]
    have hhi_t : ∀ t < T, L * (t0 + t) + a + k <= nBlock p (L + 1) := by
      intro t htT
      have ht_le : t0 <= t1 := Nat.le_of_mul_le_mul_left hgap hLpos
      have ht1 : t0 + t + 1 <= t1 := by dsimp [T] at htT; omega
      have h2 : L * (t0 + t + 1) <= L * t1 := Nat.mul_le_mul_left L ht1
      have h3 : L * t1 <= n1 := by rw [mul_comm]; exact Nat.div_mul_le_self n1 L
      have h1 : L * (t0 + t) + a < n1 := by linarith [mul_add L (t0 + t) 1]
      have hn1_hi : n1 <= nBlock p (L + 1) - k := min_le_right _ _
      omega
    exact block_deg1_good_err hp hc1_pos hc1_eq hodd hp_lin hL4 haL (by dsimp [M1]; omega)
      rfl hn0_lt hhi_t hp_t0_ge ha.2.1 ha.2.2 w
  set fA : ℕ -> ℝ := fun a => (((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) - (T:ℝ) / (2:ℝ) ^ k
  have hsum_a : |∑ a ∈ range L, fA a| <= (ε / 4) * ((L:ℝ) * (T:ℝ)) := by
    have hpart : range L = GoodA ∪ BadA := by
      ext a; simp only [GoodA, BadA, mem_union, mem_filter]
      by_cases h : M1 <= (c1 * a + s0) % L ∧ (c1 * a + s0) % L < L - M2 <;> simp [h]
    have hdisj : Disjoint GoodA BadA := disjoint_left.mpr (fun a h1 h2 =>
      (mem_filter.mp h2).2 (mem_filter.mp h1).2)
    rw [hpart, sum_union hdisj]
    have hgood_sum : |∑ a ∈ GoodA, fA a| <= (ε / 8) * ((L:ℝ) * (T:ℝ)) := by
      calc _ <= ∑ a ∈ GoodA, |fA a| := abs_sum_le_sum_abs _ _
        _ <= ∑ _a ∈ GoodA, (2:ℝ) ^ (L - M1) := sum_le_sum hGood_err
        _ = (GoodA.card:ℝ) * (2:ℝ) ^ (L - M1) := by simp
        _ <= (L:ℝ) * (2:ℝ) ^ (L - M1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])
        _ <= (L:ℝ) * ((2:ℝ) ^ L * (2:ℝ) ^ (-δ * (L:ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
            have hM1_ge : δ * (L:ℝ) <= (M1:ℝ) := by
              dsimp [M1]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
            have hM1_leL : M1 <= L := by have := hLi_L.2.2.2; dsimp [M1]; omega
            rw [← rpow_natCast (2:ℝ) (L - M1), <- rpow_natCast (2:ℝ) L,
             <- rpow_add (by norm_num : (0:ℝ) < 2)]
            apply rpow_le_rpow_of_exponent_le (by norm_num)
            rw [Nat.cast_sub hM1_leL]; linarith only [hM1_ge]
        _ <= (ε / 8) * ((L:ℝ) * (T:ℝ)) := by
            have h1 := hLe L hL_Le
            have h2 : (2:ℝ) ^ L * (2:ℝ) ^ (-δ * (L:ℝ)) <= (ε / 8) * (T:ℝ) := by
              calc (2:ℝ) ^ L * (2:ℝ) ^ (-δ * (L:ℝ))
                 <= (2:ℝ) ^ L * ((ε / 16) * (ρ * c_lo / 4)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ <= (ε / 8) * ((ρ * c_lo / 2) * (2:ℝ) ^ L) := by
                    have hpos : (0:ℝ) <= ε * (ρ * c_lo) * (2:ℝ) ^ L := by positivity
                    linarith only [hpos]
                _ <= (ε / 8) * (T:ℝ) := mul_le_mul_of_nonneg_left hT_ge (by positivity)
            nlinarith only [h2, Nat.cast_nonneg (α := ℝ) L]
    have hbad_sum : |∑ a ∈ BadA, fA a| <= (ε / 8) * ((L:ℝ) * (T:ℝ)) := by
      calc _ <= ∑ a ∈ BadA, |fA a| := abs_sum_le_sum_abs _ _
        _ <= ∑ _a ∈ BadA, (T:ℝ) := sum_le_sum fun a _ =>
            abs_card_sub_div_le ((card_filter_le _ _).trans (by rw [card_range]))
        _ = (BadA.card:ℝ) * (T:ℝ) := by simp
        _ <= ((ε / 8) * (L:ℝ)) * (T:ℝ) := mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg T)
        _ = (ε / 8) * ((L:ℝ) * (T:ℝ)) := by ring
    calc |∑ a ∈ GoodA, fA a + ∑ a ∈ BadA, fA a|
       <= |∑ a ∈ GoodA, fA a| + |∑ a ∈ BadA, fA a| := abs_add_le _ _
      _ <= (ε / 8) * ((L:ℝ) * (T:ℝ)) + (ε / 8) * ((L:ℝ) * (T:ℝ)) := add_le_add hgood_sum hbad_sum
      _ = (ε / 4) * ((L:ℝ) * (T:ℝ)) := by ring
  have hLT_le_M : (L:ℝ) * (T:ℝ) <= (M_len:ℝ) := by exact_mod_cast hLT_le_nat
  have h4Lk : 4 * (L:ℝ) + 2 * (k:ℝ) <= (ε / 4) * (M_len:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM_ge (show (0:ℝ) <= ε / 4 by positivity)
    linarith only [hLi_L.2.1, h1, Nat.cast_nonneg (α := ℝ) L]
  have h2 : (ε / 4) * ((L:ℝ) * (T:ℝ)) <= (ε / 4) * (M_len:ℝ) :=
    mul_le_mul_of_nonneg_left hLT_le_M (by positivity)
  linarith only [htrim_err, hsum_a, h4Lk, h2]
lemma poly_comp_linear_coeff {d : ℕ} (P : Polynomial ℝ) (hdeg : ∀ k > d, P.coeff k = 0) (a b:ℝ) :
    (∀ k > d, (P.comp (C a * X + C b)).coeff k = 0) ∧
    (P.comp (C a * X + C b)).coeff d = a ^ d * P.coeff d := by
  have hP : P = ∑ j ∈ range (d + 1), C (P.coeff j) * X ^ j := by
    ext k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hk : k < d + 1
    · rw [sum_eq_single k]
      · simp
      · intro m _ hmk; simp [hmk.symm]
      · intro hk'; exact absurd (mem_range.mpr hk) hk'
    · rw [sum_eq_zero]
      · exact hdeg k (by omega)
      · intro m hm; have := mem_range.mp hm; simp [show k ≠ m by omega]
  have hcomp : P.comp (C a * X + C b) =
      ∑ j ∈ range (d + 1),
        C (P.coeff j) * (C a * X + C b) ^ j := by
    conv_lhs => rw [hP]
    rw [Polynomial.sum_comp]
    apply sum_congr rfl
    intro j _
    simp [mul_comp, C_comp, pow_comp, X_comp]
  have hlin_pow : ∀ j k, ((C a * X + C b) ^ j).coeff k =
      if k <= j then (j.choose k:ℝ) * a ^ k * b ^ (j - k) else 0 := by
    intro j k
    rw [add_pow, finsetSum_coeff]
    by_cases hkj : k <= j
    · rw [if_pos hkj, sum_eq_single k]
      · rw [mul_pow, <- C_pow, <- C_pow, <- C_eq_natCast]
        have : C (a ^ k) * X ^ k * C (b ^ (j - k)) * C (j.choose k:ℝ) =
            C ((j.choose k:ℝ) * a ^ k * b ^ (j - k)) * X ^ k := by
          simp only [C_mul]; ring
        rw [this, coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro m _ hmk
        rw [mul_pow, <- C_pow, <- C_pow, <- C_eq_natCast]
        have : C (a ^ m) * X ^ m * C (b ^ (j - m)) * C (j.choose m:ℝ) =
            C ((j.choose m:ℝ) * a ^ m * b ^ (j - m)) * X ^ m := by
          simp only [C_mul]; ring
        rw [this, coeff_C_mul, coeff_X_pow, if_neg hmk.symm, mul_zero]
      · intro hk'; exact absurd (mem_range.mpr (by omega)) hk'
    · rw [if_neg hkj, sum_eq_zero]
      intro m hm
      have hm' : m <= j := by have := mem_range.mp hm; omega
      rw [mul_pow, <- C_pow, <- C_pow, <- C_eq_natCast]
      have : C (a ^ m) * X ^ m * C (b ^ (j - m)) * C (j.choose m:ℝ) =
          C ((j.choose m:ℝ) * a ^ m * b ^ (j - m)) * X ^ m := by
        simp only [C_mul]; ring
      rw [this, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  constructor
  · intro k hk
    rw [hcomp, finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    have hj' : j <= d := by have := mem_range.mp hj; omega
    rw [coeff_C_mul, hlin_pow, if_neg (by omega), mul_zero]
  · rw [hcomp, finsetSum_coeff, sum_eq_single d]
    · rw [coeff_C_mul, hlin_pow, if_pos le_rfl, Nat.choose_self, Nat.sub_self, pow_zero]
      simp; ring
    · intro j hj hjd
      have hj' : j <= d := by have := mem_range.mp hj; omega
      rw [coeff_C_mul, hlin_pow, if_neg (by omega), mul_zero]
    · intro hd'; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) hd'
lemma weyl_mod_L_small (d:ℕ) (hd : 2 <= d) (B:ℕ) (hB : 1 <= B) {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℕ, 2 <= L0 ∧ ∀ L ≥ L0, ∀ (A0:ℤ) (P : Polynomial ℝ),
      1 <= A0.natAbs -> A0.natAbs <= B →
      (∀ k > d, P.coeff k = 0) -> P.coeff d = (A0:ℝ) / (L:ℝ) →
      ‖∑ a ∈ range L, eChar (P.eval (a:ℝ))‖ / (L:ℝ) <= ε := by
  set ν:ℝ:=1 / (4 * (((d - 1) ^ 2:ℕ):ℝ))
  have hν_pos : 0 < ν := by
    have : 1 <= (d - 1) ^ 2 := Nat.one_le_pow 2 (d - 1) (by omega)
    positivity
  rcases weyl_ineq d hd ν hν_pos with ⟨C, hC, hweyl⟩
  set C':ℝ:=C * (1 + (B:ℝ) + 10)
  have hC'_pos : 0 < C' := by positivity
  set L0:ℕ:=Nat.ceil ((C' / ε ^ (2 ^ (d - 1))) ^ 2) + 2
  refine ⟨L0, by omega, ?_⟩
  intro L hL A0 P hA0_pos hA0_le hdeg hlead
  have hL2 : 2 <= L := le_trans (by omega : 2 <= L0) hL
  have hL1 : 1 <= L := by omega
  have hL_r : (1:ℝ) <= (L:ℝ) := by exact_mod_cast hL1
  have hL_pos : (0:ℝ) < (L:ℝ) := by linarith
  set g := Nat.gcd A0.natAbs L
  have hg_pos : 1 <= g := Nat.gcd_pos_of_pos_right _ hL1
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right _ _
  have hg_dvd_A : (g:ℤ) ∣ A0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set Q := L / g
  set A:ℤ:=A0 / (g:ℤ)
  have hQ_pos : 1 <= Q := Nat.div_pos (Nat.le_of_dvd hL1 hg_dvd_L) hg_pos
  have hQ_le : Q <= L := Nat.div_le_self L g
  have hg_le_B : g <= B := le_trans (Nat.le_of_dvd hA0_pos (Nat.gcd_dvd_left _ _)) hA0_le
  have hcop : Nat.Coprime A.natAbs Q := by
    have hA_abs : A.natAbs = A0.natAbs / g := by
      dsimp [A]
      rw [Int.natAbs_ediv_of_dvd hg_dvd_A, Int.natAbs_natCast]
    rw [hA_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hAQ_eq : (A:ℝ) / (Q:ℝ) = (A0:ℝ) / (L:ℝ) := by
    have hL_eq : L = g * Q := (Nat.mul_div_cancel' hg_dvd_L).symm
    have hA_eq : A0 = (g:ℤ) * A := (Int.mul_ediv_cancel' hg_dvd_A).symm
    have hg_r : (g:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQ_r : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL_r_eq : (L:ℝ) = (g:ℝ) * (Q:ℝ) := by exact_mod_cast hL_eq
    have hA_r_eq : (A0:ℝ) = (g:ℝ) * (A:ℝ) := by exact_mod_cast hA_eq
    rw [hL_r_eq, hA_r_eq]; field_simp [hg_r, hQ_r]
  have hw := hweyl L Q A P hL1 hQ_pos hcop hdeg (hlead.trans hAQ_eq.symm)
  have hexp : (((d - 1) ^ 2:ℕ):ℝ) * ν = (1 / 4:ℝ) := by
    have : (0:ℝ) < (((d - 1) ^ 2:ℕ):ℝ) := by
      exact_mod_cast Nat.one_le_pow 2 (d - 1) (by omega)
    dsimp [ν]; field_simp [this.ne']
  rw [hexp] at hw
  have h1Q : 1 / (Q:ℝ) <= (B:ℝ) / (L:ℝ) := by
    have hL_eq : (L:ℝ) = (g:ℝ) * (Q:ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hg_dvd_L).symm
    rw [hL_eq, div_le_div_iff₀ (Nat.cast_pos.mpr hQ_pos) (by positivity)]
    have : (g:ℝ) <= (B:ℝ) := by exact_mod_cast hg_le_B
    have hQr : (0:ℝ) < (Q:ℝ) := Nat.cast_pos.mpr hQ_pos
    nlinarith
  have hlog_le : 1 + log (Q:ℝ) <= 5 * (L:ℝ) ^ ((1:ℝ) / 4) := by
    have h1 : log (Q:ℝ) <= log (L:ℝ) :=
      log_le_log (Nat.cast_pos.mpr hQ_pos) (by exact_mod_cast hQ_le)
    have h2 : log (L:ℝ) <= (L:ℝ) ^ ((1:ℝ) / 4) / (1 / 4:ℝ) :=
      real_log_le_rpow_div hL_r (by norm_num)
    have h3 : (1:ℝ) <= (L:ℝ) ^ ((1:ℝ) / 4) := Real.one_le_rpow hL_r (by norm_num)
    linarith
  have hQd : (Q:ℝ) * (1 + log (Q:ℝ)) / (L:ℝ) ^ d <= (1 + log (Q:ℝ)) / (L:ℝ) := by
    have hLd : (L:ℝ) ^ 2 <= (L:ℝ) ^ d := pow_le_pow_right₀ hL_r hd
    have hQ_r : (Q:ℝ) <= (L:ℝ) := by exact_mod_cast hQ_le
    have hlog_nn : 0 <= 1 + log (Q:ℝ) := by linarith [log_nonneg (show (1:ℝ) <= Q by exact_mod_cast hQ_pos)]
    calc (Q:ℝ) * (1 + log (Q:ℝ)) / (L:ℝ) ^ d
       <= (L:ℝ) * (1 + log (Q:ℝ)) / (L:ℝ) ^ 2 := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hQ_r hlog_nn) (by positivity) hLd
      _ = (1 + log (Q:ℝ)) / (L:ℝ) := by field_simp [hL_pos.ne']
  have hL_pow_sub : (L:ℝ) ^ ((1:ℝ) / 4) * ((L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ)) = (L:ℝ) ^ (-(1:ℝ) / 2) := by
    rw [mul_div_assoc', <- rpow_add hL_pos, div_eq_mul_inv, <- rpow_neg_one,
     <- rpow_add hL_pos]
    congr 1; norm_num
  have hL_inv_le : 1 / (L:ℝ) <= (L:ℝ) ^ (-(1:ℝ) / 2) := by
    rw [one_div, <- rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hL_r (by norm_num)
  have hL_34_le : (L:ℝ) ^ ((1:ℝ) / 4) * ((B:ℝ) / (L:ℝ)) <= (B:ℝ) * (L:ℝ) ^ (-(1:ℝ) / 2) := by
    have h1 : (L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ) = (L:ℝ) ^ (-(3:ℝ) / 4) := by
      rw [div_eq_mul_inv, <- rpow_neg_one, <- rpow_add hL_pos]; congr 1; norm_num
    have h2 : (L:ℝ) ^ (-(3:ℝ) / 4) <= (L:ℝ) ^ (-(1:ℝ) / 2) :=
      rpow_le_rpow_of_exponent_le hL_r (by norm_num)
    calc (L:ℝ) ^ ((1:ℝ) / 4) * ((B:ℝ) / (L:ℝ))
        = (B:ℝ) * ((L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ)) := by ring
      _ <= (B:ℝ) * (L:ℝ) ^ (-(1:ℝ) / 2) := mul_le_mul_of_nonneg_left (h1 ▸ h2) (Nat.cast_nonneg B)
  have hrhs_le : C * (1 / (L:ℝ) + (L:ℝ) ^ ((1:ℝ) / 4) *
      (1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (L:ℝ) +
        (Q:ℝ) * (1 + log (Q:ℝ)) / (L:ℝ) ^ d)) ≤
      C' * (L:ℝ) ^ (-(1:ℝ) / 2) := by
    have hsum_in : 1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (L:ℝ) +
        (Q:ℝ) * (1 + log (Q:ℝ)) / (L:ℝ) ^ d ≤
        (B:ℝ) / (L:ℝ) + 10 * ((L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ)) := by
      have hdiv_le : (1 + log (Q:ℝ)) / (L:ℝ) <= 5 * ((L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ)) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hlog_le hL_pos.le
      linarith
    have hmul_in : (L:ℝ) ^ ((1:ℝ) / 4) *
        (1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (L:ℝ) +
          (Q:ℝ) * (1 + log (Q:ℝ)) / (L:ℝ) ^ d) ≤
        ((B:ℝ) + 10) * (L:ℝ) ^ (-(1:ℝ) / 2) := by
      calc _ <= (L:ℝ) ^ ((1:ℝ) / 4) * ((B:ℝ) / (L:ℝ) + 10 * ((L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_in (by positivity)
        _ = (L:ℝ) ^ ((1:ℝ) / 4) * ((B:ℝ) / (L:ℝ)) +
            10 * ((L:ℝ) ^ ((1:ℝ) / 4) * ((L:ℝ) ^ ((1:ℝ) / 4) / (L:ℝ))) := by ring
        _ <= (B:ℝ) * (L:ℝ) ^ (-(1:ℝ) / 2) + 10 * (L:ℝ) ^ (-(1:ℝ) / 2) := by
            rw [hL_pow_sub]; linarith
        _ = ((B:ℝ) + 10) * (L:ℝ) ^ (-(1:ℝ) / 2) := by ring
    dsimp [C']
    nlinarith
  have hfinal_pow : C' * (L:ℝ) ^ (-(1:ℝ) / 2) <= ε ^ (2 ^ (d - 1)) := by
    have hL_ge : (C' / ε ^ (2 ^ (d - 1))) ^ 2 <= (L:ℝ) := by
      have h1 : (C' / ε ^ (2 ^ (d - 1))) ^ 2 <= (L0:ℝ) := by
        dsimp [L0]; push_cast; linarith [Nat.le_ceil ((C' / ε ^ (2 ^ (d - 1))) ^ 2)]
      exact le_trans h1 (by exact_mod_cast hL)
    have hsqrt : C' / ε ^ (2 ^ (d - 1)) <= (L:ℝ) ^ ((1:ℝ) / 2) := by
      have h1 := rpow_le_rpow (by positivity) hL_ge (show (0:ℝ) <= 1 / 2 by norm_num)
      rwa [← rpow_natCast (C' / _), <- rpow_mul (by positivity),
        show ((2:ℕ):ℝ) * (1 / 2:ℝ) = 1 by norm_num, rpow_one] at h1
    rw [show (-(1:ℝ) / 2) = -((1:ℝ) / 2) by ring, rpow_neg hL_pos.le,
     <- div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsqrt
    linarith
  have hpow_bound : (‖∑ a ∈ range L, eChar (P.eval (a:ℝ))‖ / (L:ℝ)) ^ (2 ^ (d - 1)) ≤
      ε ^ (2 ^ (d - 1)) := le_trans hw (le_trans hrhs_le hfinal_pow)
  by_contra hgt
  push Not at hgt
  have : ε ^ (2 ^ (d - 1)) < (‖∑ a ∈ range L, eChar (P.eval (a:ℝ))‖ / (L:ℝ)) ^ (2 ^ (d - 1)) :=
    pow_lt_pow_left₀ hgt hε.le (by positivity)
  linarith
lemma sum_bump_delta_le {L M : ℕ} (hL : 1 <= L) {δ : ℝ} (hδ0 : 0 < δ) {c : ℤ -> ℂ}
    (hc0 : c 0 = ((3 * δ:ℝ):ℂ)) (hc1 : ∀ m, ‖c m‖ <= 1)
    (happrox : ∀ x, ‖((bump δ δ x:ℝ):ℂ) - ∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), c m * eChar ((m:ℝ) * x)‖ <= δ)
    (f : ℕ -> ℝ) (hW : ∀ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0,
      ‖∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ / (L:ℝ) <= δ / (2 * (M:ℝ) + 1)) :
    ∑ a ∈ range L, bump δ δ (f a) <= 6 * δ * (L:ℝ) := by
  have hL_pos : (0:ℝ) < (L:ℝ) := Nat.cast_pos.mpr hL
  have h1 : ∀ a : ℕ, bump δ δ (f a) ≤
      (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), c m * eChar ((m:ℝ) * f a)).re + δ := by
    intro a
    have hre := Complex.re_le_norm (((bump δ δ (f a):ℝ):ℂ) -
      ∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), c m * eChar ((m:ℝ) * f a))
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    linarith [happrox (f a)]
  have hsum : ∑ a ∈ range L, bump δ δ (f a) ≤
      (4 * δ + ∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0,
        ‖∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ / (L:ℝ)) * (L:ℝ) := by
    calc ∑ a ∈ range L, bump δ δ (f a)
       <= ∑ a ∈ range L, ((∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), c m * eChar ((m:ℝ) * f a)).re + δ) :=
          sum_le_sum (fun a _ => h1 a)
      _ = (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), c m * ∑ a ∈ range L, eChar ((m:ℝ) * f a)).re + δ * (L:ℝ) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (L:ℝ) δ]
          congr 1; rw [← Complex.re_sum, sum_comm]
          congr 1; apply sum_congr rfl; intro m _; rw [mul_sum]
      _ = (3 * δ) * (L:ℝ) + (∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0,
            c m * ∑ a ∈ range L, eChar ((m:ℝ) * f a)).re + δ * (L:ℝ) := by
          rw [← add_sum_erase _ _ (show (0:ℤ) ∈ Icc (-(M:ℤ)) (M:ℤ) from mem_Icc.mpr ⟨by omega, by omega⟩), Complex.add_re]
          have : (c 0 * ∑ a ∈ range L, eChar (((0:ℤ):ℝ) * f a)).re = (3 * δ) * (L:ℝ) := by
            rw [hc0]; simp [eChar_zero]
          rw [this]
      _ <= _ := by
          have hre_le : (∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0,
              c m * ∑ a ∈ range L, eChar ((m:ℝ) * f a)).re ≤
              ∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0, ‖∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ := by
            calc _ <= ‖∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0, c m * ∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ :=
                  Complex.re_le_norm _
              _ <= ∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0, ‖c m * ∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ :=
                  norm_sum_le _ _
              _ <= _ := sum_le_sum fun m _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc1 m)
          rw [add_mul, sum_mul]
          have hdm : ∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0,
              ‖∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ / (L:ℝ) * (L:ℝ) =
              ∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0, ‖∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ :=
            sum_congr rfl fun _ _ => div_mul_cancel₀ _ hL_pos.ne'
          rw [hdm]; linarith
  have hWsum : ∑ m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0,
      ‖∑ a ∈ range L, eChar ((m:ℝ) * f a)‖ / (L:ℝ) <= δ := by
    calc _ <= ∑ _m ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0, (δ / (2 * (M:ℝ) + 1)) := sum_le_sum hW
      _ <= (2 * (M:ℝ) + 1) * (δ / (2 * (M:ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_erase_le.trans (by rw [Int.card_Icc]; omega) :
            ((Icc (-(M:ℤ)) (M:ℤ)).erase 0).card <= 2 * M + 1)
      _ = δ := by field_simp
  nlinarith
lemma eval_map_natCast {S : Type*} [Semiring S] (p : Polynomial ℕ) (m : ℕ) :
    (p.map (Nat.castRingHom S)).eval (m : S) = ((p.eval m : ℕ) : S) :=
  eval_map_apply (f := Nat.castRingHom S) (p := p) m
lemma dvd_sub_mod_int (n L : ℕ) : (L : ℤ) ∣ (n : ℤ) - ((n % L : ℕ) : ℤ) :=
  ⟨((n / L : ℕ) : ℤ), by
    have h : (L : ℤ) * ((n / L : ℕ) : ℤ) + ((n % L : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.div_add_mod n L
    linarith⟩
lemma card_bad_a_deg_ge_two {p : Polynomial ℕ} (hp2 : 2 <= p.natDegree) (k:ℕ) (D:ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ L0 : ℕ, 4 <= L0 ∧ ∀ L ≥ L0, ∀ t0 : ℕ, champStart L <= p.eval (L * t0) →
      let r : ℕ -> Fin k -> ℕ := fun a u => (p.eval (L * t0 + a + u) - champStart L) % L
      (((range L).filter (fun a =>
        (∃ u : Fin k, (r a u:ℝ) < δ * (L:ℝ) ∨ (1 - δ) * (L:ℝ) < (r a u:ℝ)) ∨
        (∃ u v : Fin k, u < v ∧ Int.natAbs ((r a v:ℤ) - (r a u:ℤ)) <= D))).card:ℝ) ≤
        (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2) * δ * (L:ℝ) := by
  set d := p.natDegree
  set cd := p.leadingCoeff
  have hcd_pos : 1 <= cd := leadingCoeff_pos_of_natDegree_pos (by omega)
  rcases bump_trig_approx hδ0 hδ0 (by linarith) hδ0 with ⟨M, c, hc0, hc_le1, happrox⟩
  have hM_pos : 1 <= M + 1 := by omega
  rcases weyl_mod_L_small d hp2 ((M + 1) * cd) (Nat.mul_pos hM_pos hcd_pos) (ε := δ / (2 * (M:ℝ) + 1)) (by positivity)
    with ⟨L1, hL1_2, hW1⟩
  have hE2_bound : ∃ L2 ≥ 4, ∀ L ≥ L2, ∀ t0 : ℕ, champStart L <= p.eval (L * t0) →
      ∀ u v : Fin k, u < v →
        (((range L).filter (fun a =>
          Int.natAbs ((((p.eval (L * t0 + a + v) - champStart L) % L:ℕ):ℤ) -
            (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℤ)) <= D)).card:ℝ) ≤
          6 * δ * (L:ℝ) := by
    by_cases hd2 : d = 2
    ·
      set L2 := Nat.ceil (((2 * cd * k + 1:ℕ):ℝ) * ((2 * D + 2:ℕ):ℝ) / (6 * δ)) + 4
      refine ⟨L2, by omega, ?_⟩
      intro L hL t0 ht0 u v huv
      have hL1 : 1 <= L := by omega
      have hp_quad : ∀ n, p.eval n = cd * n ^ 2 + p.coeff 1 * n + p.coeff 0 := by
        intro n
        have hdeg2 : p.natDegree = 2 := hd2
        rw [eval_eq_sum_range, hdeg2]
        simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one, cd, leadingCoeff, hdeg2]; ring
      have hdiff_eq : ∀ a : ℕ, p.eval (L * t0 + a + v) - p.eval (L * t0 + a + u) =
          (2 * cd * ((v:ℕ) - (u:ℕ))) * a +
          (2 * cd * ((v:ℕ) - (u:ℕ)) * (L * t0) + cd * ((v:ℕ) ^ 2 - (u:ℕ) ^ 2) +
            p.coeff 1 * ((v:ℕ) - (u:ℕ))) := by
        intro a
        rw [hp_quad, hp_quad]
        have huv_nat : (u:ℕ) < (v:ℕ) := huv
        have huv_sq : (u:ℕ) ^ 2 <= (v:ℕ) ^ 2 := Nat.pow_le_pow_left (le_of_lt huv_nat) 2
        zify [le_of_lt huv_nat, huv_sq]
        have hmon : p.eval (L * t0 + a + u) <= p.eval (L * t0 + a + v) :=
          (poly_eval_strictMono (by omega)).monotone (by omega)
        rw [hp_quad, hp_quad] at hmon
        zify [hmon]
        ring
      set b := 2 * cd * ((v:ℕ) - (u:ℕ))
      set s := 2 * cd * ((v:ℕ) - (u:ℕ)) * (L * t0) + cd * ((v:ℕ) ^ 2 - (u:ℕ) ^ 2) +
          p.coeff 1 * ((v:ℕ) - (u:ℕ))
      have hb_pos : 1 <= b := by
        have : 1 <= (v:ℕ) - (u:ℕ) := by have : (u:ℕ) < (v:ℕ) := huv; omega
        dsimp [b]; nlinarith
      have hb_le : b <= 2 * cd * k := by
        have : (v:ℕ) - (u:ℕ) <= k := by have := v.isLt; omega
        dsimp [b]; exact Nat.mul_le_mul_left _ this
      have hsub : (range L).filter (fun a =>
          Int.natAbs ((((p.eval (L * t0 + a + v) - champStart L) % L:ℕ):ℤ) -
            (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℤ)) <= D) ⊆
          (range L).filter (fun a => (b * a + s) % L < D + 1 ∨ L - D <= (b * a + s) % L) := by
        intro a ha
        rw [mem_filter] at ha ⊢
        refine ⟨ha.1, ?_⟩
        set rv := (p.eval (L * t0 + a + v) - champStart L) % L
        set ru := (p.eval (L * t0 + a + u) - champStart L) % L
        have hru_lt : ru < L := Nat.mod_lt _ hL1
        have hrv_lt : rv < L := Nat.mod_lt _ hL1
        have hge_u : champStart L <= p.eval (L * t0 + a + u) :=
          le_trans ht0 ((poly_eval_strictMono (by omega)).monotone (by omega))
        have hge_uv : p.eval (L * t0 + a + u) <= p.eval (L * t0 + a + v) :=
          (poly_eval_strictMono (by omega)).monotone (by omega)
        have hmod : (b * a + s) % L =
            if ru <= rv then rv - ru else L + rv - ru := by
          have hba : b * a + s = (p.eval (L * t0 + a + v) - champStart L) -
              (p.eval (L * t0 + a + u) - champStart L) := by
            rw [← hdiff_eq a]; omega
          have hdiv_v := Nat.div_add_mod (p.eval (L * t0 + a + v) - champStart L) L
          have hdiv_u := Nat.div_add_mod (p.eval (L * t0 + a + u) - champStart L) L
          have h1 : p.eval (L * t0 + a + u) - champStart L + (b * a + s) =
              p.eval (L * t0 + a + v) - champStart L := by omega
          have hmod1 : (ru + (b * a + s) % L) % L = rv := by
            have : (p.eval (L * t0 + a + u) - champStart L + (b * a + s)) % L = rv := by rw [h1]
            rwa [Nat.add_mod] at this
          have hrem_lt : (b * a + s) % L < L := Nat.mod_lt _ hL1
          by_cases hsum : ru + (b * a + s) % L < L
          · rw [Nat.mod_eq_of_lt hsum] at hmod1; split_ifs <;> omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod1; split_ifs <;> omega
        rw [hmod]
        have habs : Int.natAbs ((rv:ℤ) - (ru:ℤ)) <= D := ha.2
        split_ifs with hle
        · left; omega
        · right; omega
      have hcard := (card_le_card hsub).trans (card_linear_congr_bad hL1 hb_pos)
      have hcard_r : (((range L).filter (fun a =>
          Int.natAbs ((((p.eval (L * t0 + a + v) - champStart L) % L:ℕ):ℤ) -
            (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℤ)) <= D)).card:ℝ) ≤
          ((2 * cd * k + 1:ℕ):ℝ) * ((2 * D + 2:ℕ):ℝ) := by
        have hnat : (b + 1) * (D + 1 + D) <= (2 * cd * k + 1) * (2 * D + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact_mod_cast le_trans hcard hnat
      have hL_ge : ((2 * cd * k + 1:ℕ):ℝ) * ((2 * D + 2:ℕ):ℝ) / (6 * δ) <= (L:ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L2] at hL; omega))
      rw [div_le_iff₀ (by positivity)] at hL_ge
      linarith
    ·
      have hd3 : 3 <= d := by omega
      have hdm1 : 2 <= d - 1 := by omega
      set B2 := (M + 1) * d * cd * (k + 1)
      have hB2_pos : 1 <= B2 := by dsimp [B2]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos (by omega)) hcd_pos) (by omega)
      rcases weyl_mod_L_small (d - 1) hdm1 B2 hB2_pos (ε := δ / (2 * (M:ℝ) + 1)) (by positivity)
        with ⟨L2a, hL2a, hW2⟩
      set L2 := max L2a (Nat.ceil ((D:ℝ) / δ) + 4)
      refine ⟨L2, by omega, ?_⟩
      intro L hL t0 ht0 u v huv
      have hL_L2a : L2a <= L := le_trans (le_max_left _ _) hL
      have hL_D : (D:ℝ) / δ <= (L:ℝ) := by
        have : (Nat.ceil ((D:ℝ) / δ) + 4:ℝ) <= (L:ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hL
        linarith [Nat.le_ceil ((D:ℝ) / δ)]
      have hL1 : 1 <= L := by omega
      have hL_pos : (0:ℝ) < (L:ℝ) := Nat.cast_pos.mpr hL1
      set pR : Polynomial ℝ := p.map (Nat.castRingHom ℝ)
      set Q : Polynomial ℝ :=
        C (1 / (L:ℝ)) *
          (pR.comp (X + C ((v:ℕ):ℝ)) -
            pR.comp (X + C ((u:ℕ):ℝ)))
      have hQ_deg : (∀ j > d - 1, Q.coeff j = 0) ∧
          Q.coeff (d - 1) = (((d * ((v:ℕ) - (u:ℕ)) * cd:ℕ):ℝ)) / (L:ℝ) := by
        have hpR_deg : ∀ j > d, pR.coeff j = 0 := by
          intro j hj; simp [pR, coeff_map, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j from hj)]
        have hpR_lead : pR.coeff d = (cd:ℝ) := by
          dsimp [pR, cd, d]; rw [coeff_map, coeff_natDegree]; rfl
        have hdiff_comp : pR.comp (X + C ((v:ℕ):ℝ)) -
            pR.comp (X + C ((u:ℕ):ℝ)) =
            (polyDiff ((v:ℕ) - (u:ℕ)) pR).comp (C 1 * X + C ((u:ℕ):ℝ)) := by
          unfold polyDiff
          rw [sub_comp, comp_assoc, add_comp,
            X_comp, C_comp, C_1, one_mul]
          congr 2; rw [add_assoc, <- C_add]
          congr 1; rw [← Nat.cast_add, Nat.add_sub_cancel' (le_of_lt huv)]
        have hpd := polyDiff_coeff_ge (by omega : 1 <= d) ((v:ℕ) - (u:ℕ)) pR hpR_deg
        have hpc := poly_comp_linear_coeff (polyDiff ((v:ℕ) - (u:ℕ)) pR) hpd.1 1 ((u:ℕ):ℝ)
        constructor
        · intro j hj
          dsimp [Q]; rw [coeff_C_mul, hdiff_comp, hpc.1 j hj, mul_zero]
        · dsimp [Q]; rw [coeff_C_mul, hdiff_comp, hpc.2, one_pow, one_mul, hpd.2, hpR_lead]
          push_cast; ring
      have hbump_ge : ∀ a ∈ range L,
          (if Int.natAbs ((((p.eval (L * t0 + a + v) - champStart L) % L:ℕ):ℤ) -
              (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℤ)) <= D then (1:ℝ) else 0) ≤
          bump δ δ (Q.eval (a:ℝ)) := by
        intro a _
        split_ifs with hbad
        · apply le_of_eq (bump_eq_one_of_le hδ0 _).symm
          set rv := (p.eval (L * t0 + a + v) - champStart L) % L
          set ru := (p.eval (L * t0 + a + u) - champStart L) % L
          have hmod_int : ∃ q : ℤ, Q.eval (a:ℝ) = ((rv:ℝ) - (ru:ℝ)) / (L:ℝ) + (q:ℝ) := by
            have hQe : Q.eval (a:ℝ) = (((p.eval (a + v):ℕ):ℝ) - ((p.eval (a + u):ℕ):ℝ)) / (L:ℝ) := by
              dsimp [Q, pR]
              simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X]
              rw [← Nat.cast_add, <- Nat.cast_add, eval_map_natCast, eval_map_natCast]; ring
            have hcong : ∀ m : ℕ, (L:ℤ) ∣ ((p.eval (L * t0 + m):ℕ):ℤ) - ((p.eval m:ℕ):ℤ) := by
              intro m
              have h1 : ((p.eval (L * t0 + m) : ℕ) : ZMod L) = ((p.eval m : ℕ) : ZMod L) := by
                have : NeZero L := ⟨by omega⟩
                have hm_eq : ((L * t0 + m:ℕ) : ZMod L) = (m : ZMod L) := by
                  push_cast; simp
                rw [← eval_map_natCast, <- eval_map_natCast, hm_eq]
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr h1
            have hd1 := hcong (a + v)
            have hd2 := hcong (a + u)
            have hge_v : champStart L <= p.eval (L * t0 + a + v) :=
              le_trans ht0 ((poly_eval_strictMono (by omega)).monotone (by omega))
            have hge_u : champStart L <= p.eval (L * t0 + a + u) :=
              le_trans ht0 ((poly_eval_strictMono (by omega)).monotone (by omega))
            have hd3 : (L:ℤ) ∣ (((p.eval (a + v):ℕ):ℤ) - ((p.eval (a + u):ℕ):ℤ)) - ((rv:ℤ) - (ru:ℤ)) := by
              have hrv : (L:ℤ) ∣ ((p.eval (L * t0 + a + v) - champStart L:ℕ):ℤ) - (rv:ℤ) :=
                dvd_sub_mod_int _ L
              have hru : (L:ℤ) ∣ ((p.eval (L * t0 + a + u) - champStart L:ℕ):ℤ) - (ru:ℤ) :=
                dvd_sub_mod_int _ L
              have hsub_eq : ((p.eval (L * t0 + a + v) - champStart L:ℕ):ℤ) -
                  ((p.eval (L * t0 + a + u) - champStart L:ℕ):ℤ) =
                  ((p.eval (L * t0 + a + v):ℕ):ℤ) - ((p.eval (L * t0 + a + u):ℕ):ℤ) := by
                rw [Nat.cast_sub hge_v, Nat.cast_sub hge_u]; ring
              have htot : (((p.eval (a + v):ℕ):ℤ) - ((p.eval (a + u):ℕ):ℤ)) - ((rv:ℤ) - (ru:ℤ)) =
                  (((p.eval (L * t0 + a + v) - champStart L:ℕ):ℤ) - (rv:ℤ)) -
                  (((p.eval (L * t0 + a + u) - champStart L:ℕ):ℤ) - (ru:ℤ)) -
                  (((p.eval (L * t0 + (a + v)):ℕ):ℤ) - ((p.eval (a + v):ℕ):ℤ)) +
                  (((p.eval (L * t0 + (a + u)):ℕ):ℤ) - ((p.eval (a + u):ℕ):ℤ)) := by
                have ha1 : L * t0 + (a + v) = L * t0 + a + v := by omega
                have ha2 : L * t0 + (a + u) = L * t0 + a + u := by omega
                rw [ha1, ha2]; linarith
              rw [htot]
              exact dvd_add (dvd_sub (dvd_sub hrv hru) hd1) hd2
            rcases hd3 with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            rw [hQe]
            have hq_r : (((p.eval (a + v):ℕ):ℝ) - ((p.eval (a + u):ℕ):ℝ)) - ((rv:ℝ) - (ru:ℝ)) =
                (L:ℝ) * (q:ℝ) := by exact_mod_cast hq
            field_simp [hL_pos.ne']; linarith
          rcases hmod_int with ⟨q, hq⟩
          rw [hq, distToInt_add_int]
          have hdist_le : distToInt (((rv:ℝ) - (ru:ℝ)) / (L:ℝ)) <= |((rv:ℝ) - (ru:ℝ)) / (L:ℝ)| := by
            set y := ((rv:ℝ) - (ru:ℝ)) / (L:ℝ)
            have hy_abs : |y| <= 1 := by
              rw [abs_div, abs_of_pos hL_pos, div_le_one hL_pos, abs_le]
              have h1 : (rv:ℝ) < (L:ℝ) := by exact_mod_cast Nat.mod_lt _ hL1
              have h2 : (ru:ℝ) < (L:ℝ) := by exact_mod_cast Nat.mod_lt _ hL1
              constructor <;> linarith [Nat.cast_nonneg (α := ℝ) rv, Nat.cast_nonneg (α := ℝ) ru]
            by_cases hy0 : 0 <= y
            · by_cases hy1 : y < 1
              · unfold distToInt; rw [Int.fract_eq_self.mpr ⟨hy0, hy1⟩, abs_of_nonneg hy0]
                exact min_le_left _ _
              · have hy_eq : y = 1 := le_antisymm (by rwa [abs_of_nonneg hy0] at hy_abs) (not_lt.mp hy1)
                rw [hy_eq]; unfold distToInt; simp
            · push Not at hy0
              rw [← distToInt_neg, abs_of_neg hy0]
              have hny0 : 0 <= -y := by linarith
              by_cases hny1 : -y < 1
              · unfold distToInt; rw [Int.fract_eq_self.mpr ⟨hny0, hny1⟩]; exact min_le_left _ _
              · have : -y = 1 := le_antisymm (by rw [abs_of_neg hy0] at hy_abs; exact hy_abs) (not_lt.mp hny1)
                rw [this]; unfold distToInt; simp
          have hD_le : |((rv:ℝ) - (ru:ℝ)) / (L:ℝ)| <= (D:ℝ) / (L:ℝ) := by
            rw [abs_div, abs_of_pos hL_pos]
            apply div_le_div_of_nonneg_right _ hL_pos.le
            have : (Int.natAbs ((rv:ℤ) - (ru:ℤ)):ℝ) <= (D:ℝ) := by exact_mod_cast hbad
            rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
              Int.cast_natCast, Int.cast_natCast] at this
          have hDL : (D:ℝ) / (L:ℝ) <= δ := by
            rw [div_le_iff₀ hL_pos]; rw [div_le_iff₀ hδ0] at hL_D; linarith
          exact le_trans hdist_le (le_trans hD_le hDL)
        · exact bump_nonneg _ _ _
      have hcard_le : (((range L).filter (fun a =>
          Int.natAbs ((((p.eval (L * t0 + a + v) - champStart L) % L:ℕ):ℤ) -
            (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℤ)) <= D)).card:ℝ) ≤
          ∑ a ∈ range L, bump δ δ (Q.eval (a:ℝ)) := by
        rw [card_filter, Nat.cast_sum]
        apply sum_le_sum
        intro a ha
        have := hbump_ge a ha
        split_ifs at this ⊢ <;> simpa using this
      refine le_trans hcard_le (sum_bump_delta_le hL1 hδ0 (by rw [hc0]; congr 1; ring) hc_le1 happrox (fun a => Q.eval (a:ℝ)) ?_)
      intro m hm
      have hm0 : m ≠ 0 := (mem_erase.mp hm).1
      have hmM : m.natAbs <= M := by have := mem_Icc.mp (mem_erase.mp hm).2; omega
      set Pm : Polynomial ℝ := C (m:ℝ) * Q
      have hPm_eval : ∀ a : ℕ, (m:ℝ) * Q.eval (a:ℝ) = Pm.eval (a:ℝ) := fun a => by simp [Pm]
      simp_rw [hPm_eval]
      set A0:ℤ:=m * ((d * ((v:ℕ) - (u:ℕ)) * cd:ℕ):ℤ)
      have hA0_pos : 1 <= A0.natAbs := by
        simp only [A0, Int.natAbs_mul, Int.natAbs_natCast]
        have h1 : 1 <= m.natAbs := by omega
        have h2 : 1 <= (v:ℕ) - (u:ℕ) := by have : (u:ℕ) < (v:ℕ) := huv; omega
        exact Nat.mul_pos h1 (Nat.mul_pos (Nat.mul_pos (by omega) h2) hcd_pos)
      have hA0_le : A0.natAbs <= B2 := by
        simp only [A0, B2, Int.natAbs_mul, Int.natAbs_natCast]
        have hvu : (v:ℕ) - (u:ℕ) <= k + 1 := by have := v.isLt; omega
        calc m.natAbs * (d * ((v:ℕ) - (u:ℕ)) * cd)
           <= (M + 1) * (d * (k + 1) * cd) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right cd (Nat.mul_le_mul_left d hvu))
          _ = (M + 1) * d * cd * (k + 1) := by ring
      apply hW2 L hL_L2a A0 Pm hA0_pos hA0_le
      · intro j hj; dsimp [Pm]; rw [coeff_C_mul, hQ_deg.1 j hj, mul_zero]
      · dsimp [Pm, A0]; rw [coeff_C_mul, hQ_deg.2]; push_cast; ring
  rcases hE2_bound with ⟨L2, hL2_4, hE2⟩
  refine ⟨max L1 L2, le_trans hL2_4 (le_max_right _ _), ?_⟩
  intro L hL t0 ht0
  have hL_L1 : L1 <= L := le_trans (le_max_left _ _) hL
  have hL_L2 : L2 <= L := le_trans (le_max_right _ _) hL
  have hL1 : 1 <= L := by omega
  have hL_pos : (0:ℝ) < (L:ℝ) := Nat.cast_pos.mpr hL1
  have hE1 : ∀ u : Fin k,
      (((range L).filter (fun a =>
        (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℝ) < δ * (L:ℝ) ∨
        (1 - δ) * (L:ℝ) < (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℝ))).card:ℝ) ≤
        6 * δ * (L:ℝ) := by
    intro u
    set pR : Polynomial ℝ := p.map (Nat.castRingHom ℝ)
    set Q1 : Polynomial ℝ :=
      C (1 / (L:ℝ)) * (pR.comp (C 1 * X + C ((u:ℕ):ℝ)) -
        C (champStart L:ℝ))
    have hQ1_deg : (∀ j > d, Q1.coeff j = 0) ∧ Q1.coeff d = (cd:ℝ) / (L:ℝ) := by
      have hpR_deg : ∀ j > d, pR.coeff j = 0 := by
        intro j hj; simp [pR, coeff_map, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j from hj)]
      have hpR_lead : pR.coeff d = (cd:ℝ) := by
        dsimp [pR, cd, d]; rw [coeff_map, coeff_natDegree]; rfl
      have hpc := poly_comp_linear_coeff pR hpR_deg 1 ((u:ℕ):ℝ)
      constructor
      · intro j hj
        dsimp [Q1]; rw [coeff_C_mul, coeff_sub, hpc.1 j hj,
          coeff_C, if_neg (by omega), sub_zero, mul_zero]
      · dsimp [Q1]; rw [coeff_C_mul, coeff_sub, hpc.2, one_pow, one_mul,
          hpR_lead, coeff_C, if_neg (by omega), sub_zero]; ring
    have hbump_ge : ∀ a ∈ range L,
        (if (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℝ) < δ * (L:ℝ) ∨
            (1 - δ) * (L:ℝ) < (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℝ)
          then (1:ℝ) else 0) <= bump δ δ (Q1.eval (a:ℝ)) := by
      intro a _
      split_ifs with hbad
      · apply le_of_eq (bump_eq_one_of_le hδ0 _).symm
        set ru := (p.eval (L * t0 + a + u) - champStart L) % L
        have hge_u : champStart L <= p.eval (L * t0 + a + u) :=
          le_trans ht0 ((poly_eval_strictMono (by omega)).monotone (by omega))
        have hmod_int : ∃ q : ℤ, Q1.eval (a:ℝ) = (ru:ℝ) / (L:ℝ) + (q:ℝ) := by
          have hQe : Q1.eval (a:ℝ) = (((p.eval (a + u):ℕ):ℝ) - (champStart L:ℝ)) / (L:ℝ) := by
            dsimp [Q1, pR]
            simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, one_mul]
            rw [← Nat.cast_add, eval_map_natCast]; ring
          have hcong : (L:ℤ) ∣ ((p.eval (L * t0 + (a + u)):ℕ):ℤ) - ((p.eval (a + u):ℕ):ℤ) := by
            have : NeZero L := ⟨by omega⟩
            have h1 : ((p.eval (L * t0 + (a + u)) : ℕ) : ZMod L) = ((p.eval (a + u) : ℕ) : ZMod L) := by
              have hm_eq : ((L * t0 + (a + u):ℕ) : ZMod L) = ((a + u:ℕ) : ZMod L) := by
                push_cast; simp
              rw [← eval_map_natCast, <- eval_map_natCast, hm_eq]
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr h1
          have hru : (L:ℤ) ∣ ((p.eval (L * t0 + a + u) - champStart L:ℕ):ℤ) - (ru:ℤ) :=
            dvd_sub_mod_int _ L
          have htot : (((p.eval (a + u):ℕ):ℤ) - (champStart L:ℤ)) - (ru:ℤ) =
              (((p.eval (L * t0 + a + u) - champStart L:ℕ):ℤ) - (ru:ℤ)) -
              (((p.eval (L * t0 + (a + u)):ℕ):ℤ) - ((p.eval (a + u):ℕ):ℤ)) := by
            have : L * t0 + (a + u) = L * t0 + a + u := by omega
            rw [this, Nat.cast_sub hge_u]; ring
          rcases dvd_sub hru hcong with ⟨q, hq⟩
          rw [← htot] at hq
          refine ⟨q, ?_⟩
          rw [hQe]
          have hq_r : (((p.eval (a + u):ℕ):ℝ) - (champStart L:ℝ)) - (ru:ℝ) = (L:ℝ) * (q:ℝ) := by
            exact_mod_cast hq
          field_simp [hL_pos.ne']; linarith
        rcases hmod_int with ⟨q, hq⟩
        rw [hq, distToInt_add_int]
        have hru_lt : (ru:ℝ) / (L:ℝ) < 1 := (div_lt_one hL_pos).mpr (by exact_mod_cast Nat.mod_lt _ hL1)
        unfold distToInt
        rw [Int.fract_eq_self.mpr ⟨by positivity, hru_lt⟩]
        rcases hbad with h1 | h2
        · exact le_trans (min_le_left _ _) ((div_le_iff₀ hL_pos).mpr (le_of_lt h1))
        · exact le_trans (min_le_right _ _) (by
            have : 1 - δ < (ru:ℝ) / (L:ℝ) := (lt_div_iff₀ hL_pos).mpr h2
            linarith)
      · exact bump_nonneg _ _ _
    have hcard_le : (((range L).filter (fun a =>
        (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℝ) < δ * (L:ℝ) ∨
        (1 - δ) * (L:ℝ) < (((p.eval (L * t0 + a + u) - champStart L) % L:ℕ):ℝ))).card:ℝ) ≤
        ∑ a ∈ range L, bump δ δ (Q1.eval (a:ℝ)) := by
      rw [card_filter, Nat.cast_sum]
      apply sum_le_sum; intro a ha; have := hbump_ge a ha; split_ifs at this ⊢ <;> simpa using this
    refine le_trans hcard_le (sum_bump_delta_le hL1 hδ0 (by rw [hc0]; congr 1; ring) hc_le1 happrox (fun a => Q1.eval (a:ℝ)) ?_)
    intro m hm
    have hm0 : m ≠ 0 := (mem_erase.mp hm).1
    have hmM : m.natAbs <= M := by have := mem_Icc.mp (mem_erase.mp hm).2; omega
    set Pm : Polynomial ℝ := C (m:ℝ) * Q1
    have hPm_eval : ∀ a : ℕ, (m:ℝ) * Q1.eval (a:ℝ) = Pm.eval (a:ℝ) := fun a => by simp [Pm]
    simp_rw [hPm_eval]
    set A0:ℤ:=m * (cd:ℤ)
    have hA0_pos : 1 <= A0.natAbs := by
      dsimp [A0]; rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_pos (by omega) hcd_pos
    have hA0_le : A0.natAbs <= (M + 1) * cd := by
      dsimp [A0]; rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right cd (by omega)
    apply hW1 L hL_L1 A0 Pm hA0_pos hA0_le
    · intro j hj; dsimp [Pm]; rw [coeff_C_mul, hQ1_deg.1 j hj, mul_zero]
    · dsimp [Pm, A0]; rw [coeff_C_mul, hQ1_deg.2]; push_cast; ring
  intro r
  set P1 : Fin k -> ℕ -> Prop := fun u a => (r a u:ℝ) < δ * (L:ℝ) ∨ (1 - δ) * (L:ℝ) < (r a u:ℝ)
  set P2 : Fin k × Fin k -> ℕ -> Prop := fun uv a => Int.natAbs ((r a uv.2:ℤ) - (r a uv.1:ℤ)) <= D
  set S_bad := (range L).filter (fun a => (∃ u : Fin k, P1 u a) ∨ (∃ u v : Fin k, u < v ∧ P2 (u, v) a))
  set U1 := (univ : Finset (Fin k)).biUnion (fun u => (range L).filter (P1 u))
  set U2 := ((univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2)).biUnion (fun uv => (range L).filter (P2 uv))
  have hsub : S_bad ⊆ U1 ∪ U2 := by
    intro a ha; rw [mem_filter] at ha; rw [mem_union]
    rcases ha.2 with ⟨u, hu⟩ | ⟨u, v, huv, huv_bad⟩
    · exact Or.inl (mem_biUnion.mpr ⟨u, mem_univ u, mem_filter.mpr ⟨ha.1, hu⟩⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_filter.mpr ⟨ha.1, huv_bad⟩⟩)
  have hU1_card : (U1.card:ℝ) <= 6 * (k:ℝ) * δ * (L:ℝ) := by
    have h1 : (U1.card:ℝ) <= ∑ u : Fin k, (((range L).filter (P1 u)).card:ℝ) := by exact_mod_cast card_biUnion_le
    calc (U1.card:ℝ) <= ∑ _u : Fin k, (6 * δ * (L:ℝ)) := le_trans h1 (sum_le_sum (fun u _ => hE1 u))
      _ = 6 * (k:ℝ) * δ * (L:ℝ) := by simp; ring
  have hU2_card : (U2.card:ℝ) <= 6 * (k:ℝ) ^ 2 * δ * (L:ℝ) := by
    have h1 : (U2.card:ℝ) <= ∑ uv ∈ (univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2),
        (((range L).filter (P2 uv)).card:ℝ) := by exact_mod_cast card_biUnion_le
    calc (U2.card:ℝ) <= ∑ _uv ∈ (univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2), (6 * δ * (L:ℝ)) :=
          le_trans h1 (sum_le_sum (fun uv huv => hE2 L hL_L2 t0 ht0 uv.1 uv.2 (mem_filter.mp huv).2))
      _ = ((((univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2)).card:ℝ)) * (6 * δ * (L:ℝ)) := by simp
      _ <= (k:ℝ) ^ 2 * (6 * δ * (L:ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_filter_le _ _).trans (by simp [sq])
      _ = 6 * (k:ℝ) ^ 2 * δ * (L:ℝ) := by ring
  have htot : (S_bad.card:ℝ) <= (U1.card:ℝ) + (U2.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le U1 U2)
  linarith
lemma reduce_dyadic_frac {C_nat N v : ℕ} {M : ℤ} (hC : 1 <= C_nat) (_hM : M ≠ 0)
    (hndvd : ¬ (2 ^ v ∣ M.natAbs)) :
    ∃ (A:ℤ) (Q:ℕ), 1 <= Q ∧ Nat.Coprime A.natAbs Q ∧
      ((C_nat:ℝ) * (M:ℝ)) / (2:ℝ) ^ N = (A:ℝ) / (Q:ℝ) ∧
      Q <= 2 ^ N ∧ 2 ^ N <= Q * (C_nat * 2 ^ v) := by
  set num:ℤ:=(C_nat:ℤ) * M
  set g := Nat.gcd num.natAbs (2 ^ N)
  have hg_pos : 1 <= g := Nat.gcd_pos_of_pos_right _ (by positivity)
  have hg_dvd_2N : g ∣ 2 ^ N := Nat.gcd_dvd_right _ _
  have hg_dvd_num : (g:ℤ) ∣ num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set Q := 2 ^ N / g
  set A:ℤ:=num / (g:ℤ)
  have hQ_pos : 1 <= Q := Nat.div_pos (Nat.le_of_dvd (by positivity) hg_dvd_2N) hg_pos
  have hcop : Nat.Coprime A.natAbs Q := by
    have hA_abs : A.natAbs = num.natAbs / g := by
      dsimp [A]; rw [Int.natAbs_ediv_of_dvd hg_dvd_num, Int.natAbs_natCast]
    rw [hA_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : ((C_nat:ℝ) * (M:ℝ)) / (2:ℝ) ^ N = (A:ℝ) / (Q:ℝ) := by
    have h2N : 2 ^ N = g * Q := (Nat.mul_div_cancel' hg_dvd_2N).symm
    have hnum_eq : num = (g:ℤ) * A := (Int.mul_ediv_cancel' hg_dvd_num).symm
    have hg_r : (g:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQ_r : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2N_r : (2:ℝ) ^ N = (g:ℝ) * (Q:ℝ) := by exact_mod_cast h2N
    have hnum_r : (C_nat:ℝ) * (M:ℝ) = (g:ℝ) * (A:ℝ) := by
      have : (num:ℝ) = (g:ℝ) * (A:ℝ) := by exact_mod_cast hnum_eq
      dsimp [num] at this; push_cast at this; exact this
    rw [h2N_r, hnum_r]; field_simp [hg_r, hQ_r]
  have hg_le : g <= C_nat * 2 ^ v := by
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_2N with ⟨e, _, hge⟩
    have hdvd_prod : 2 ^ e ∣ C_nat * M.natAbs := by
      rw [← hge]
      have hnum : num.natAbs = C_nat * M.natAbs := by
        dsimp [num]; rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [← hnum]; exact Nat.gcd_dvd_left _ _
    rcases exists_two_pow_mul_odd C_nat hC with ⟨e1, c', hC_eq, hodd⟩
    have he1_le : 2 ^ e1 <= C_nat := by
      have hc' : 1 <= c' := by rcases hodd with ⟨m, rfl⟩; omega
      rw [hC_eq]; exact Nat.le_mul_of_pos_right _ hc'
    have he_lt : e < e1 + v := by
      by_contra hge_ev
      push Not at hge_ev
      have h2ev : 2 ^ (e1 + v) ∣ C_nat * M.natAbs :=
        dvd_trans (Nat.pow_dvd_pow 2 hge_ev) hdvd_prod
      rw [hC_eq, pow_add, mul_assoc] at h2ev
      have h2v : 2 ^ v ∣ c' * M.natAbs := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h2ev
      have hcop2 : Nat.Coprime (2 ^ v) c' := (Nat.coprime_two_left.mpr hodd).pow_left v
      exact hndvd (hcop2.dvd_of_dvd_mul_left h2v)
    rw [hge]
    calc 2 ^ e <= 2 ^ (e1 + v) := Nat.pow_le_pow_right (by norm_num) (le_of_lt he_lt)
      _ = 2 ^ e1 * 2 ^ v := pow_add 2 e1 v
      _ <= C_nat * 2 ^ v := Nat.mul_le_mul_right _ he1_le
  refine ⟨A, Q, hQ_pos, hcop, hfrac, Nat.div_le_self _ _, ?_⟩
  have h2N : 2 ^ N = Q * g := by rw [mul_comm]; exact (Nat.mul_div_cancel' hg_dvd_2N).symm
  rw [h2N]
  exact Nat.mul_le_mul_left Q hg_le
lemma block_deg_ge2_thresholds {d cd k H L0 L_bad : ℕ} (hd2 : 2 <= d) (hcd_pos : 1 <= cd)
    (hL0_4 : 4 <= L0) {ε ρ c_lo δ Cw ε_w cT : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hclo_pos : 0 < c_lo) (hδ_pos : 0 < δ)
    (hδ_le_12d : δ <= 1 / (2 * (d:ℝ))) (hCw_pos : 0 < Cw) (hεw_pos : 0 < ε_w) (hcT_pos : 0 < cT) :
    ∃ L_big ≥ max L0 L_bad, ∀ L ≥ L_big,
      (4 * (L:ℝ) + 2 * (k:ℝ)) <= min (ε / 8) (1 / 2) * (ρ * c_lo * (2:ℝ) ^ ((L:ℝ) / (d:ℝ))) ∧
      1 <= δ * (L:ℝ) ∧
      Cw * (1 / (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)) +
        (2:ℝ) ^ (δ / 2 * (L:ℝ)) *
          ((cd:ℝ) * (L:ℝ) ^ (d - 1) * (2:ℝ) ^ (Nat.log 2 H + 1) / (2:ℝ) ^ (δ * (L:ℝ)) +
            (1 + (L:ℝ)) / (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)) +
            (2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)) ^ d)) <= ε_w := by
  have hp : 0 < d := by omega
  have h1 := tendsto_pow_mul_two_rpow_neg 1 (show (0:ℝ) < 1 / (d:ℝ) by positivity)
  have h2 := tendsto_pow_mul_two_rpow_neg (d - 1) (show (0:ℝ) < δ / 2 by positivity)
  have h3 := tendsto_pow_mul_two_rpow_neg 2 (show (0:ℝ) < 1 / (d:ℝ) - δ / 2 by
    have h4d : δ / 2 <= 1 / (4 * (d:ℝ)) := by
      linarith [hδ_le_12d, show (1 / (2 * (d:ℝ))) / 2 = 1 / (4 * (d:ℝ)) by ring]
    have : (0:ℝ) < 1 / (d:ℝ) := by positivity
    linarith [show 1 / (4 * (d:ℝ)) = (1 / 4) * (1 / (d:ℝ)) by ring])
  have h4 := tendsto_pow_mul_two_rpow_neg (d + 1) (show (0:ℝ) < δ / 2 by positivity)
  have g1 := (Metric.tendsto_atTop.mp h1) (min (ε / 8) (1 / 2) * (ρ * c_lo) / (4 + 2 * (k:ℝ))) (by positivity)
  have g1b := (Metric.tendsto_atTop.mp h1) (cT * ε_w / (4 * Cw)) (by positivity)
  have g2 := (Metric.tendsto_atTop.mp h2) (ε_w / (4 * Cw * ((cd:ℝ) * (2:ℝ) ^ (Nat.log 2 H + 1)))) (by positivity)
  have g3 := (Metric.tendsto_atTop.mp h3) (cT * ε_w / (8 * Cw)) (by positivity)
  have g4 := (Metric.tendsto_atTop.mp h4) (cT ^ d * ε_w / (8 * Cw)) (by positivity)
  rcases g1 with ⟨L_a, hLa⟩
  rcases g1b with ⟨L_ab, hLab⟩
  rcases g2 with ⟨L_b, hLb⟩
  rcases g3 with ⟨L_c, hLc⟩
  rcases g4 with ⟨L_d, hLd⟩
  set L_δ := Nat.ceil (1 / δ) + 1
  refine ⟨max (max L0 L_bad) (max (max L_a L_ab) (max (max L_b L_c) (max L_d L_δ))),
    le_max_left _ _, ?_⟩
  intro L hL
  have hL4 : 4 <= L := le_trans hL0_4 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
  have hL1_r : (1:ℝ) <= (L:ℝ) := by exact_mod_cast (by omega : 1 <= L)
  have hLa' := hLa L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)))
  have hLab' := hLab L (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)))
  have hLb' := hLb L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))))
  have hLc' := hLc L (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))))
  have hLd' := hLd L (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))))
  have hLδ' : L_δ <= L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)))
  simp only [dist_eq, sub_zero, pow_one] at hLa' hLab' hLb' hLc' hLd'
  rw [abs_of_pos (by positivity)] at hLa' hLab' hLb' hLc' hLd'
  have hδL : 1 <= δ * (L:ℝ) := by
    have : 1 / δ <= (L:ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_δ] at hLδ'; omega))
    rwa [div_le_iff₀ hδ_pos, mul_comm] at this
  have h2Ld_neg : (2:ℝ) ^ (-(1 / (d:ℝ)) * (L:ℝ)) = ((2:ℝ) ^ ((L:ℝ) / (d:ℝ)))⁻¹ := by
    rw [← rpow_neg (by norm_num)]; congr 1; ring
  refine ⟨?_, hδL, ?_⟩
  · rw [h2Ld_neg] at hLa'
    have h1 : (L:ℝ) <= min (ε / 8) (1 / 2) * (ρ * c_lo) / (4 + 2 * (k:ℝ)) * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hLa') (show (0:ℝ) <= (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) by positivity)
      rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at this
    have h2 : (4 + 2 * (k:ℝ)) * (L:ℝ) <= min (ε / 8) (1 / 2) * (ρ * c_lo * (2:ℝ) ^ ((L:ℝ) / (d:ℝ))) := by
      have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) <= 4 + 2 * (k:ℝ) by positivity)
      have hne : (4 + 2 * (k:ℝ)) ≠ 0 := by positivity
      field_simp [hne] at this; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · set Tlo := cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)
    set E := (2:ℝ) ^ (δ / 2 * (L:ℝ))
    set Q1 := (cd:ℝ) * (L:ℝ) ^ (d - 1) * (2:ℝ) ^ (Nat.log 2 H + 1) / (2:ℝ) ^ (δ * (L:ℝ))
    have hp1 : 1 / Tlo <= ε_w / (4 * Cw) := by
      dsimp [Tlo]; rw [h2Ld_neg] at hLab'
      have hpos : (0:ℝ) < (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) := by positivity
      rw [div_div_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (le_of_lt hLab') hpos.le
      rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
      nlinarith only [this, show cT * ε_w / (4 * Cw) * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) =
        ε_w / (4 * Cw) * (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ))) by ring]
    have hp2 : E * Q1 <= ε_w / (4 * Cw) := by
      have hexp_eq : E / (2:ℝ) ^ (δ * (L:ℝ)) = (2:ℝ) ^ (-(δ / 2) * (L:ℝ)) := by
        dsimp [E]; rw [← rpow_sub (by norm_num)]; congr 1; ring
      have hrew : E * Q1 = ((cd:ℝ) * (2:ℝ) ^ (Nat.log 2 H + 1)) * ((L:ℝ) ^ (d - 1) * (2:ℝ) ^ (-(δ / 2) * (L:ℝ))) := by
        dsimp [Q1]; rw [← hexp_eq]; ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hLb') (show (0:ℝ) <= (cd:ℝ) * (2:ℝ) ^ (Nat.log 2 H + 1) by positivity)
      have hne : ((cd:ℝ) * (2:ℝ) ^ (Nat.log 2 H + 1)) ≠ 0 := by positivity
      calc _ <= ((cd:ℝ) * (2:ℝ) ^ (Nat.log 2 H + 1)) * (ε_w / (4 * Cw * ((cd:ℝ) * (2:ℝ) ^ (Nat.log 2 H + 1)))) := hmul
        _ = ε_w / (4 * Cw) := by field_simp [hne, hCw_pos.ne']
    have hp3 : E * ((1 + (L:ℝ)) / Tlo) <= ε_w / (4 * Cw) := by
      have h1L : 1 + (L:ℝ) <= 2 * (L:ℝ) := by linarith
      have hexp_eq : E / (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) = (2:ℝ) ^ (-(1 / (d:ℝ) - δ / 2) * (L:ℝ)) := by
        dsimp [E]; rw [← rpow_sub (by norm_num)]; congr 1; ring
      have hrew : E * ((2 * (L:ℝ)) / Tlo) = (2 / cT) * ((L:ℝ) ^ 2 * (2:ℝ) ^ (-(1 / (d:ℝ) - δ / 2) * (L:ℝ))) := by
        dsimp [Tlo]; rw [← hexp_eq]; field_simp [hcT_pos.ne']
      calc E * ((1 + (L:ℝ)) / Tlo) <= E * ((2 * (L:ℝ)) / Tlo) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1L (by positivity)) (by positivity)
        _ = (2 / cT) * ((L:ℝ) ^ 2 * (2:ℝ) ^ (-(1 / (d:ℝ) - δ / 2) * (L:ℝ))) := hrew
        _ <= (2 / cT) * (cT * ε_w / (8 * Cw)) := mul_le_mul_of_nonneg_left (le_of_lt hLc') (by positivity)
        _ = ε_w / (4 * Cw) := by field_simp [hcT_pos.ne', hCw_pos.ne']; ring
    have hp4 : E * ((2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / Tlo ^ d) <= ε_w / (4 * Cw) := by
      have h1L : 1 + (L:ℝ) <= 2 * (L:ℝ) := by linarith
      have hpow_d : ((2:ℝ) ^ ((L:ℝ) / (d:ℝ))) ^ d = (2:ℝ) ^ (L:ℝ) := by
        rw [← rpow_natCast ((2:ℝ) ^ ((L:ℝ) / (d:ℝ))) d, <- rpow_mul (by norm_num)]
        rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      have hden : Tlo ^ d = cT ^ d * (2:ℝ) ^ (L:ℝ) / (L:ℝ) ^ d := by dsimp [Tlo]; rw [div_pow, mul_pow, hpow_d]
      have hexp_eq : E * (2:ℝ) ^ ((1 - δ) * (L:ℝ)) / (2:ℝ) ^ (L:ℝ) = (2:ℝ) ^ (-(δ / 2) * (L:ℝ)) := by
        dsimp [E]; rw [← rpow_add (by norm_num), <- rpow_sub (by norm_num)]; congr 1; ring
      have hrew : E * ((2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (2 * (L:ℝ)) / Tlo ^ d) =
          (2 / cT ^ d) * ((L:ℝ) ^ (d + 1) * (2:ℝ) ^ (-(δ / 2) * (L:ℝ))) := by
        rw [hden, <- hexp_eq, pow_succ]
        have h2L_ne : (2:ℝ) ^ (L:ℝ) ≠ 0 := by positivity
        have hcTd_ne : cT ^ d ≠ 0 := by positivity
        have hLd_ne : (L:ℝ) ^ d ≠ 0 := by positivity
        field_simp [h2L_ne, hcTd_ne, hLd_ne]
      calc E * ((2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / Tlo ^ d)
         <= E * ((2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (2 * (L:ℝ)) / Tlo ^ d) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (by positivity)) (by positivity)) (by positivity)
        _ = (2 / cT ^ d) * ((L:ℝ) ^ (d + 1) * (2:ℝ) ^ (-(δ / 2) * (L:ℝ))) := hrew
        _ <= (2 / cT ^ d) * (cT ^ d * ε_w / (8 * Cw)) := mul_le_mul_of_nonneg_left (le_of_lt hLd') (by positivity)
        _ = ε_w / (4 * Cw) := by field_simp [hcT_pos.ne', hCw_pos.ne']; ring
    have htot : 1 / Tlo + E * (Q1 + (1 + (L:ℝ)) / Tlo + (2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / Tlo ^ d) <= ε_w / Cw := by
      have hdist : E * (Q1 + (1 + (L:ℝ)) / Tlo + (2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / Tlo ^ d) =
        E * Q1 + E * ((1 + (L:ℝ)) / Tlo) + E * ((2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / Tlo ^ d) := by ring
      have h4 : 4 * (ε_w / (4 * Cw)) = ε_w / Cw := by field_simp [hCw_pos.ne']
      linarith only [hp1, hp2, hp3, hp4, hdist, h4]
    calc Cw * _ <= Cw * (ε_w / Cw) := mul_le_mul_of_nonneg_left htot hCw_pos.le
      _ = ε_w := mul_div_cancel₀ _ hCw_pos.ne'
lemma block_deg_ge2_weyl_freq {d cd k H L T : ℕ} (hd2 : 2 <= d) (hcd_pos : 1 <= cd)
    (hLpos : 1 <= L) (hT_pos : 1 <= T)
    {δ Cw cT ε : ℝ} (hδ_pos : 0 < δ) (hCw_pos : 0 < Cw) (hcT_pos : 0 < cT) (hε : 0 < ε)
    (hweyl : ∀ (T' Q : ℕ) (A : ℤ) (P : Polynomial ℝ), 1 <= T' -> 1 <= Q -> Nat.Coprime A.natAbs Q →
      (∀ m > d, P.coeff m = 0) -> P.coeff d = (A:ℝ) / (Q:ℝ) →
      (‖∑ t ∈ range T', eChar (P.eval (t:ℝ))‖ / (T':ℝ)) ^ (2 ^ (d - 1)) <=
        Cw * (1 / (T':ℝ) + (T':ℝ) ^ ((((d - 1) ^ 2:ℕ):ℝ) * (δ / (2 * (((d - 1) ^ 2:ℕ):ℝ)))) *
          (1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (T':ℝ) + (Q:ℝ) * (1 + log (Q:ℝ)) / (T':ℝ) ^ d)))
    (hT_ge : cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ) <= (T:ℝ)) (hT_le_2L : (T:ℝ) <= (2:ℝ) ^ L)
    (hbig22 : Cw * (1 / (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)) +
        (2:ℝ) ^ (δ / 2 * (L:ℝ)) *
          ((cd:ℝ) * (L:ℝ) ^ (d - 1) * (2:ℝ) ^ (Nat.log 2 H + 1) / (2:ℝ) ^ (δ * (L:ℝ)) +
            (1 + (L:ℝ)) / (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)) +
            (2:ℝ) ^ ((1 - δ) * (L:ℝ)) * (1 + (L:ℝ)) / (cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ)) ^ d)) <=
      (ε / (16 * (((2 * H + 1) ^ k:ℕ):ℝ))) ^ (2 ^ (d - 1)))
    (r_a : Fin k -> ℕ)
    (hr_pos : ∀ u : Fin k, 1 <= r_a u ∧ r_a u < L)
    (hr_sep : ∀ u v : Fin k, u ≠ v -> Nat.log 2 H + 2 < Int.natAbs ((r_a v:ℤ) - (r_a u:ℤ)))
    (hj_bounds : ∀ u : Fin k, δ * (L:ℝ) <= ((L - 1 - r_a u + 1:ℕ):ℝ) ∧
      ((L - 1 - r_a u + 1:ℕ):ℝ) <= (1 - δ) * (L:ℝ))
    (X_poly : Fin k -> Polynomial ℝ)
    (hX_deg : ∀ u : Fin k, (∀ m > d, (X_poly u).coeff m = 0) ∧
      (X_poly u).coeff d = (cd:ℝ) * (L:ℝ) ^ (d - 1) / (2:ℝ) ^ (L - 1 - r_a u + 1)) :
    ∀ h ∈ (Fintype.piFinset (fun _ : Fin k => Icc (-(H:ℤ)) (H:ℤ))).erase 0,
      ‖∑ t ∈ range T, eChar (∑ u : Fin k, (h u:ℝ) * ((X_poly u).eval (t:ℝ) - 1 / 4))‖ / (T:ℝ) <=
        ε / (16 * (((2 * H + 1) ^ k:ℕ):ℝ)) := by
  set j_of : Fin k -> ℕ := fun u => L - 1 - r_a u
  set N_freq : ℕ := (2 * H + 1) ^ k
  have hNfreq_pos : 1 <= N_freq := Nat.one_le_pow k _ (by omega)
  set ε_w : ℝ := (ε / (16 * (N_freq:ℝ))) ^ (2 ^ (d - 1))
  intro h hh
  have hh0 : h ≠ 0 := (mem_erase.mp hh).1
  have hhH : ∀ u : Fin k, (h u).natAbs <= H := by
    intro u; have := mem_Icc.mp ((Fintype.mem_piFinset.mp (mem_erase.mp hh).2) u); omega
  set Ph : Polynomial ℝ := ∑ u : Fin k, C (h u:ℝ) * (X_poly u - C (1 / 4))
  have hPh_eval : ∀ t : ℕ, ∑ u : Fin k, (h u:ℝ) * ((X_poly u).eval (t:ℝ) - 1 / 4) =
      Ph.eval (t:ℝ) := fun t => by simp [Ph, eval_finsetSum]
  simp_rw [hPh_eval]
  have hPh_deg : ∀ m > d, Ph.coeff m = 0 := by
    intro m hm
    dsimp [Ph]; rw [finsetSum_coeff]
    apply sum_eq_zero; intro u _
    rw [coeff_C_mul, coeff_sub, (hX_deg u).1 m hm, coeff_C, if_neg (by omega), sub_zero, mul_zero]
  have hPh_lead : Ph.coeff d =
      (cd:ℝ) * (L:ℝ) ^ (d - 1) * ∑ u : Fin k, (h u:ℝ) / (2:ℝ) ^ (j_of u + 1) := by
    dsimp [Ph]; rw [finsetSum_coeff, mul_sum]
    apply sum_congr rfl; intro u _
    rw [coeff_C_mul, coeff_sub, (hX_deg u).2, coeff_C, if_neg (by omega), sub_zero]; ring
  set supp := univ.filter (fun u : Fin k => h u ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    apply hh0; ext u; by_contra hu
    have : u ∈ supp := mem_filter.mpr ⟨mem_univ u, hu⟩
    rw [hempty] at this; exact notMem_empty u this
  rcases exists_max_image supp j_of hsupp_ne with ⟨umax, humax_mem, humax⟩
  have humax_ne : h umax ≠ 0 := (mem_filter.mp humax_mem).2
  set M_int:ℤ:=∑ u ∈ supp, h u * (2:ℤ) ^ (j_of umax - j_of u)
  have hsum_eq : ∑ u : Fin k, (h u:ℝ) / (2:ℝ) ^ (j_of u + 1) =
      (M_int:ℝ) / (2:ℝ) ^ (j_of umax + 1) := by
    have h1 : ∑ u : Fin k, (h u:ℝ) / (2:ℝ) ^ (j_of u + 1) =
        ∑ u ∈ supp, (h u:ℝ) / (2:ℝ) ^ (j_of u + 1) := by
      rw [← sum_subset (filter_subset (fun u : Fin k => h u ≠ 0) univ)]
      intro u _ hu; rw [mem_filter] at hu; push Not at hu; rw [hu (mem_univ u)]; simp
    rw [h1]; dsimp [M_int]; push_cast; rw [sum_div]
    apply sum_congr rfl; intro u hu
    have hle : j_of u <= j_of umax := humax u hu
    have hpow : (2:ℝ) ^ (j_of umax + 1) = (2:ℝ) ^ (j_of u + 1) * (2:ℝ) ^ (j_of umax - j_of u) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp
  set v := Nat.log 2 H + 1
  have hndvd : ¬ (2 ^ v ∣ M_int.natAbs) := by
    have hsplit_M : M_int = h umax + ∑ u ∈ supp.erase umax, h u * (2:ℤ) ^ (j_of umax - j_of u) := by
      dsimp [M_int]; rw [← add_sum_erase _ _ humax_mem, Nat.sub_self, pow_zero, mul_one]
    have hdvd_rest : ((2 ^ v:ℕ):ℤ) ∣ ∑ u ∈ supp.erase umax, h u * (2:ℤ) ^ (j_of umax - j_of u) := by
      apply Finset.dvd_sum; intro u hu
      have hne : u ≠ umax := (mem_erase.mp hu).1
      have hle : j_of u <= j_of umax := humax u (mem_erase.mp hu).2
      have hsep := hr_sep u umax hne
      have hj_diff : v <= j_of umax - j_of u := by
        have hru := (hr_pos u).2; have hrum := (hr_pos umax).2
        have heq_abs : Int.natAbs ((r_a umax:ℤ) - (r_a u:ℤ)) = j_of umax - j_of u := by
          dsimp [j_of] at hle ⊢; omega
        dsimp [v]; omega
      exact dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow 2 hj_diff) (h u)
    intro hdvd_M
    have hdvd_M' : ((2 ^ v:ℕ):ℤ) ∣ M_int := Int.natCast_dvd.mpr hdvd_M
    have hdvd_hu : ((2 ^ v:ℕ):ℤ) ∣ h umax := by
      have := dvd_sub hdvd_M' hdvd_rest; rwa [hsplit_M, add_sub_cancel_right] at this
    have hdvd_abs : 2 ^ v ∣ (h umax).natAbs := Int.natCast_dvd.mp hdvd_hu
    have hle_abs : 2 ^ v <= (h umax).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr humax_ne) hdvd_abs
    have hlt_pow : H < 2 ^ v := Nat.lt_pow_succ_log_self (by norm_num) H
    have := hhH umax; omega
  have hM_ne : M_int ≠ 0 := by intro h0; apply hndvd; rw [h0, Int.natAbs_zero]; exact dvd_zero _
  rcases reduce_dyadic_frac (C_nat := cd * L ^ (d - 1)) (N := j_of umax + 1) (v := v)
      (Nat.mul_pos hcd_pos (Nat.pow_pos hLpos)) hM_ne hndvd with ⟨A, Q, hQ_pos, hcop, hAQ_eq, hQ_le, hQ_ge⟩
  have hPh_lead_AQ : Ph.coeff d = (A:ℝ) / (Q:ℝ) := by rw [hPh_lead, hsum_eq, <- hAQ_eq]; push_cast; ring
  have hw := hweyl T Q A Ph hT_pos hQ_pos hcop hPh_deg hPh_lead_AQ
  have hexp : (((d - 1) ^ 2:ℕ):ℝ) * (δ / (2 * (((d - 1) ^ 2:ℕ):ℝ))) = δ / 2 := by
    have : (0:ℝ) < (((d - 1) ^ 2:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow 2 (d - 1) (by omega)
    field_simp [this.ne']
  rw [hexp] at hw
  have hT_rpow : (T:ℝ) ^ (δ / 2) <= (2:ℝ) ^ (δ / 2 * (L:ℝ)) := by
    calc (T:ℝ) ^ (δ / 2) <= ((2:ℝ) ^ L) ^ (δ / 2) := rpow_le_rpow (Nat.cast_nonneg T) hT_le_2L (by positivity)
      _ = (2:ℝ) ^ (δ / 2 * (L:ℝ)) := by rw [← rpow_natCast (2:ℝ) L, <- rpow_mul (by norm_num), mul_comm]
  have hQ_r_le : (Q:ℝ) <= (2:ℝ) ^ ((1 - δ) * (L:ℝ)) := by
    calc (Q:ℝ) <= (2:ℝ) ^ (j_of umax + 1) := by exact_mod_cast hQ_le
      _ = (2:ℝ) ^ (((j_of umax + 1:ℕ):ℝ)) := (rpow_natCast _ _).symm
      _ <= (2:ℝ) ^ ((1 - δ) * (L:ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (hj_bounds umax).2
  have h1Q_le : 1 / (Q:ℝ) <= (cd:ℝ) * (L:ℝ) ^ (d - 1) * (2:ℝ) ^ v / (2:ℝ) ^ (δ * (L:ℝ)) := by
    have h1 : (2:ℝ) ^ (δ * (L:ℝ)) <= (2:ℝ) ^ (j_of umax + 1) := by
      rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) (hj_bounds umax).1
    have h2 : (2:ℝ) ^ (j_of umax + 1) <= (Q:ℝ) * ((cd:ℝ) * (L:ℝ) ^ (d - 1) * (2:ℝ) ^ v) := by exact_mod_cast hQ_ge
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hQ_pos) (by positivity), one_mul, mul_comm _ (Q:ℝ)]
    exact le_trans h1 h2
  have hlogQ_le : 1 + log (Q:ℝ) <= 1 + (L:ℝ) := by
    have h1 : log (Q:ℝ) <= log ((2:ℝ) ^ L) := by
      apply log_le_log (Nat.cast_pos.mpr hQ_pos)
      have : Q <= 2 ^ L := le_trans hQ_le (Nat.pow_le_pow_right (by norm_num) (by have := (hr_pos umax).1; dsimp [j_of]; omega))
      exact_mod_cast this
    have h2 : log ((2:ℝ) ^ L) = (L:ℝ) * log 2 := by rw [log_pow]
    have h3 : log 2 <= 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hT_lo_pos : 0 < cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ) := by positivity
  have hrhs_le : Cw * (1 / (T:ℝ) + (T:ℝ) ^ (δ / 2) *
      (1 / (Q:ℝ) + (1 + log (Q:ℝ)) / (T:ℝ) + (Q:ℝ) * (1 + log (Q:ℝ)) / (T:ℝ) ^ d)) <= ε_w := by
    refine le_trans ?_ hbig22
    apply mul_le_mul_of_nonneg_left _ hCw_pos.le
    apply add_le_add (one_div_le_one_div_of_le hT_lo_pos hT_ge)
    apply mul_le_mul hT_rpow _ (by positivity) (by positivity)
    apply add_le_add (add_le_add h1Q_le (div_le_div₀ (by positivity) hlogQ_le hT_lo_pos hT_ge))
    exact div_le_div₀ (by positivity) (mul_le_mul hQ_r_le hlogQ_le
      (by linarith [log_nonneg (show (1:ℝ) <= Q by exact_mod_cast hQ_pos)]) (by positivity))
      (pow_pos hT_lo_pos d) (pow_le_pow_left₀ hT_lo_pos.le hT_ge d)
  have hpow_le : (‖∑ t ∈ range T, eChar (Ph.eval (t:ℝ))‖ / (T:ℝ)) ^ (2 ^ (d - 1)) <=
      (ε / (16 * (N_freq:ℝ))) ^ (2 ^ (d - 1)) := le_trans hw hrhs_le
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ (n := 2 ^ (d - 1)) hgt (by positivity) (Nat.ne_of_gt (Nat.pow_pos (by norm_num : 0 < 2)))
  linarith
lemma block_deg_ge2_prod_avg {k H T : ℕ} (hk : 1 <= k) (hT_pos : 1 <= T) {ε : ℝ} (hε : 0 < ε)
    (y : ℕ -> Fin k -> ℝ)
    (hWeyl_freq : ∀ h ∈ (Fintype.piFinset (fun _ : Fin k => Icc (-(H:ℤ)) (H:ℤ))).erase 0,
      ‖∑ t ∈ range T, eChar (∑ u : Fin k, (h u:ℝ) * y t u)‖ / (T:ℝ) <=
        ε / (16 * (((2 * H + 1) ^ k:ℕ):ℝ)))
    (bFun : ℝ -> ℝ) (cF : ℤ -> ℂ) (c0r : ℝ)
    (hb01 : ∀ x, 0 <= bFun x ∧ bFun x <= 1) (hcF0 : cF 0 = (c0r:ℂ)) (hcFle : ∀ m, ‖cF m‖ <= 1)
    (hFapp : ∀ x, ‖((bFun x:ℝ):ℂ) - ∑ m ∈ Icc (-(H:ℤ)) (H:ℤ), cF m * eChar ((m:ℝ) * x)‖ <=
      min 1 (ε / (16 * (k:ℝ) * (2:ℝ) ^ k))) :
    |(∑ t ∈ range T, ∏ u : Fin k, bFun (y t u)) - c0r ^ k * (T:ℝ)| <= (ε / 8) * (T:ℝ) := by
  set N_freq : ℕ := (2 * H + 1) ^ k
  have hNfreq_pos : 1 <= N_freq := Nat.one_le_pow k _ (by omega)
  set ε_trig : ℝ := min 1 (ε / (16 * (k:ℝ) * (2:ℝ) ^ k))
  have hε_trig_pos : 0 < ε_trig := by positivity
  set Freqs := Fintype.piFinset (fun _ : Fin k => Icc (-(H:ℤ)) (H:ℤ))
  set P_trig : ℝ -> ℂ := fun x => ∑ m ∈ Icc (-(H:ℤ)) (H:ℤ), cF m * eChar ((m:ℝ) * x)
  have hP_norm : ∀ x, ‖P_trig x‖ <= 2 := by
    intro x
    have h2 : ‖((bFun x:ℝ):ℂ)‖ <= 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 x).1]; exact (hb01 x).2
    have h3 := norm_sub_norm_le (P_trig x) ((bFun x:ℝ):ℂ)
    rw [norm_sub_rev] at h3
    linarith [hFapp x, min_le_left (1:ℝ) (ε / (16 * (k:ℝ) * (2:ℝ) ^ k))]
  have hpt_diff : ∀ t : ℕ, |∏ u : Fin k, bFun (y t u) - (∏ u : Fin k, P_trig (y t u)).re| <= ε / 16 := by
    intro t
    have hre : ∏ u : Fin k, bFun (y t u) - (∏ u : Fin k, P_trig (y t u)).re =
        (∏ u : Fin k, ((bFun (y t u):ℝ):ℂ) - ∏ u : Fin k, P_trig (y t u)).re := by
      rw [Complex.sub_re, <- Complex.ofReal_prod, Complex.ofReal_re]
    rw [hre]
    calc _ <= ‖∏ u : Fin k, ((bFun (y t u):ℝ):ℂ) - ∏ u : Fin k, P_trig (y t u)‖ := Complex.abs_re_le_norm _
      _ <= (k:ℝ) * (2:ℝ) ^ (k - 1) * ε_trig := norm_prod_sub_prod_le (by norm_num)
          (fun u => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 _).1]; exact le_trans (hb01 _).2 (by norm_num))
          (fun u => hP_norm _) (fun u => hFapp _)
      _ <= (k:ℝ) * (2:ℝ) ^ k * (ε / (16 * (k:ℝ) * (2:ℝ) ^ k)) := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) (Nat.cast_nonneg k))
          (min_le_right _ _) hε_trig_pos.le (by positivity)
      _ = ε / 16 := by have hk_r : (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr hk; field_simp [hk_r.ne']
  set Sb := ∑ t ∈ range T, ∏ u : Fin k, bFun (y t u)
  set Sp := ∑ t ∈ range T, ∏ u : Fin k, P_trig (y t u)
  set R_f := ∑ h ∈ Freqs.erase 0, (∏ u : Fin k, cF (h u)) * ∑ t ∈ range T, eChar (∑ u : Fin k, (h u:ℝ) * y t u)
  have hexpand : Sp = ((c0r ^ k:ℝ):ℂ) * (T:ℂ) + R_f := by
    have hprod_expand : ∀ t : ℕ, ∏ u : Fin k, P_trig (y t u) =
        ∑ h ∈ Freqs, (∏ u : Fin k, cF (h u)) * eChar (∑ u : Fin k, (h u:ℝ) * y t u) := by
      intro t; dsimp [P_trig, Freqs]; rw [← Finset.sum_prod_piFinset]
      apply sum_congr rfl; intro h _; rw [prod_mul_distrib]; congr 1
      have heprod : ∀ (s : Finset (Fin k)) (g : Fin k -> ℝ), ∏ u ∈ s, eChar (g u) = eChar (∑ u ∈ s, g u) := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp [eChar_zero]
        | insert x s hxs ih => rw [prod_insert hxs, sum_insert hxs, eChar_add, ih]
      exact heprod univ _
    dsimp [Sp, R_f]; simp_rw [hprod_expand]; rw [sum_comm]
    have h0_mem : (0 : Fin k -> ℤ) ∈ Freqs :=
      Fintype.mem_piFinset.mpr (fun _ => by simp only [Pi.zero_apply, mem_Icc]; omega)
    rw [← add_sum_erase _ _ h0_mem]; congr 1
    · simp [hcF0, eChar_zero]; ring
    · apply sum_congr rfl; intro h _; rw [← mul_sum]
  have hfreq_err : ‖R_f‖ <= (ε / 16) * (T:ℝ) := by
    dsimp [R_f]
    calc _ <= ∑ h ∈ Freqs.erase 0, ‖(∏ u : Fin k, cF (h u)) * ∑ t ∈ range T, eChar (∑ u : Fin k, (h u:ℝ) * y t u)‖ := norm_sum_le _ _
      _ <= ∑ _h ∈ Freqs.erase 0, (ε / (16 * (N_freq:ℝ))) * (T:ℝ) := sum_le_sum fun h hh => by
          rw [norm_mul]
          have hprod_le : ‖∏ u : Fin k, cF (h u)‖ <= 1 :=
            (Finset.norm_prod_le _ _).trans ((prod_le_prod (fun _ _ => norm_nonneg _) (fun u _ => hcFle (h u))).trans (by simp))
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hprod_le) ((div_le_iff₀ (Nat.cast_pos.mpr hT_pos)).mp (hWeyl_freq h hh))
      _ <= (N_freq:ℝ) * ((ε / (16 * (N_freq:ℝ))) * (T:ℝ)) := by
          rw [sum_const, nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hFc : Freqs.card <= N_freq := by
            dsimp [Freqs, N_freq]; rw [Fintype.card_piFinset]
            simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
            exact Nat.pow_le_pow_left (by omega) k
          exact_mod_cast card_erase_le.trans hFc
      _ = (ε / 16) * (T:ℝ) := by field_simp
  have hpart1 : |Sb - Sp.re| <= (ε / 16) * (T:ℝ) := by
    dsimp [Sb, Sp]; rw [Complex.re_sum, <- sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => hpt_diff t).trans (by simp [mul_comm]))
  have hpart2 : |Sp.re - c0r ^ k * (T:ℝ)| <= (ε / 16) * (T:ℝ) := by
    have : Sp.re - c0r ^ k * (T:ℝ) = R_f.re := by
      rw [hexpand, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im]; ring
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hfreq_err
  have htri := abs_add_le (Sb - Sp.re) (Sp.re - c0r ^ k * (T:ℝ))
  rw [sub_add_sub_cancel] at htri
  linarith
lemma block_deg_ge2_bump_setup (k : ℕ) (hk : 1 <= k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (H : ℕ) (cU cL : ℤ -> ℂ),
      0 < η ∧ η < 1 / 8 ∧
      (1 / 2 + η) ^ k - (1 / 2:ℝ) ^ k <= ε / 16 ∧
      (1 / 2:ℝ) ^ k - (1 / 2 - η) ^ k <= ε / 16 ∧
      cU 0 = ((1 / 2 + η:ℝ):ℂ) ∧ cL 0 = ((1 / 2 - η:ℝ):ℂ) ∧
      (∀ m, ‖cU m‖ <= 1) ∧ (∀ m, ‖cL m‖ <= 1) ∧
      (∀ x, ‖((bump (1 / 4) η x:ℝ):ℂ) - ∑ m ∈ Icc (-(H:ℤ)) (H:ℤ), cU m * eChar ((m:ℝ) * x)‖ <=
        min 1 (ε / (16 * (k:ℝ) * (2:ℝ) ^ k))) ∧
      (∀ x, ‖((bump (1 / 4 - η) η x:ℝ):ℂ) - ∑ m ∈ Icc (-(H:ℤ)) (H:ℤ), cL m * eChar ((m:ℝ) * x)‖ <=
        min 1 (ε / (16 * (k:ℝ) * (2:ℝ) ^ k))) := by
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < 1 / 8 ∧
      (1 / 2 + η) ^ k - (1 / 2:ℝ) ^ k <= ε / 16 ∧
      (1 / 2:ℝ) ^ k - (1 / 2 - η) ^ k <= ε / 16 := by
    have hcont1 : Continuous (fun t : ℝ => (1 / 2 + t) ^ k - (1 / 2:ℝ) ^ k) :=
      ((continuous_const.add continuous_id).pow k).sub continuous_const
    have hcont2 : Continuous (fun t : ℝ => (1 / 2:ℝ) ^ k - (1 / 2 - t) ^ k) :=
      continuous_const.sub ((continuous_const.sub continuous_id).pow k)
    have h1 := Metric.continuousAt_iff.mp (hcont1.continuousAt (x := 0)) (ε / 16) (by positivity)
    have h2 := Metric.continuousAt_iff.mp (hcont2.continuousAt (x := 0)) (ε / 16) (by positivity)
    rcases h1 with ⟨δ1, hδ1, h1⟩
    rcases h2 with ⟨δ2, hδ2, h2⟩
    set η := min (1 / 16) (min (δ1 / 2) (δ2 / 2))
    have hη_pos : 0 < η := by positivity
    refine ⟨η, hη_pos, by linarith [min_le_left (1 / 16:ℝ) (min (δ1 / 2) (δ2 / 2))], ?_, ?_⟩
    · have hlt : dist η 0 < δ1 := by
        rw [dist_eq, sub_zero, abs_of_pos hη_pos]
        exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
      have := h1 hlt
      simp only [add_zero, sub_self, dist_eq, sub_zero] at this
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) this)
    · have hlt : dist η 0 < δ2 := by
        rw [dist_eq, sub_zero, abs_of_pos hη_pos]
        exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
      have := h2 hlt
      simp only [sub_zero, sub_self, dist_eq, sub_zero] at this
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) this)
  rcases hη_exists with ⟨η, hη0, hη8, hη_up, hη_lo⟩
  set ε_trig:ℝ:=min 1 (ε / (16 * (k:ℝ) * (2:ℝ) ^ k))
  have hε_trig_pos : 0 < ε_trig := by positivity
  rcases bump_trig_approx (w := 1 / 4) (η := η) (ε := ε_trig) (by norm_num) hη0 (by linarith) hε_trig_pos
    with ⟨H1, c_up, hc_up0, hc_up_le1, happrox_up⟩
  rcases bump_trig_approx (w := 1 / 4 - η) (η := η) (ε := ε_trig) (by linarith) hη0 (by linarith) hε_trig_pos
    with ⟨H2, c_lo_f, hc_lo0, hc_lo_le1, happrox_lo⟩
  set H := max H1 H2
  set cU : ℤ -> ℂ := fun m => if m ∈ Icc (-(H1:ℤ)) (H1:ℤ) then c_up m else 0
  set cL : ℤ -> ℂ := fun m => if m ∈ Icc (-(H2:ℤ)) (H2:ℤ) then c_lo_f m else 0
  have hsum_pad : ∀ (H':ℕ) (c' : ℤ -> ℂ) (x:ℝ), H' <= H →
      ∑ m ∈ Icc (-(H:ℤ)) (H:ℤ), (if m ∈ Icc (-(H':ℤ)) (H':ℤ) then c' m else 0) * eChar ((m:ℝ) * x) =
      ∑ m ∈ Icc (-(H':ℤ)) (H':ℤ), c' m * eChar ((m:ℝ) * x) := by
    intro H' c' x hH'
    rw [← sum_subset (show Icc (-(H':ℤ)) (H':ℤ) ⊆ Icc (-(H:ℤ)) (H:ℤ) by
      intro m hm; rw [mem_Icc] at hm ⊢; omega)]
    · apply sum_congr rfl; intro m hm; rw [if_pos hm]
    · intro m _ hm; rw [if_neg hm, zero_mul]
  refine ⟨η, H, cU, cL, hη0, hη8, hη_up, hη_lo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [cU]; rw [if_pos (mem_Icc.mpr ⟨by omega, by omega⟩), hc_up0]; congr 1; ring
  · dsimp [cL]; rw [if_pos (mem_Icc.mpr ⟨by omega, by omega⟩), hc_lo0]; congr 1; ring
  · intro m; dsimp [cU]; split_ifs <;> [exact hc_up_le1 m; simp]
  · intro m; dsimp [cL]; split_ifs <;> [exact hc_lo_le1 m; simp]
  · intro x; dsimp [cU]; rw [hsum_pad H1 c_up x (le_max_left _ _)]; exact happrox_up x
  · intro x; dsimp [cL]; rw [hsum_pad H2 c_lo_f x (le_max_right _ _)]; exact happrox_lo x
lemma block_equidist_deg_ge_two {p : Polynomial ℕ} (hp2 : 2 <= p.natDegree) (k:ℕ) (hk : 1 <= k)
    (w : Fin k -> Fin 2) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ L1 : ℕ, 4 <= L1 ∧ ∀ L ≥ L1, ∀ N_end : ℕ,
      nBlock p L <= N_end -> N_end <= nBlock p (L + 1) →
      ρ * ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) <= ((N_end - nBlock p L:ℕ):ℝ) →
      |(((Ico (nBlock p L) N_end).filter
          (fun n => ∀ u : Fin k, OMA.S_mo_501598.comp p (n + u) = (w u:ℕ))).card:ℝ) -
        ((N_end - nBlock p L:ℕ):ℝ) / (2:ℝ) ^ k| <= ε * ((N_end - nBlock p L:ℕ):ℝ) := by
  have hp : 0 < p.natDegree := by omega
  set d := p.natDegree
  set cd := p.leadingCoeff
  have hcd_pos : 1 <= cd := leadingCoeff_pos_of_natDegree_pos hp
  rcases nBlock_growth hp with ⟨L0, c_lo, hL0_4, hclo_pos, hgrowth⟩
  rcases block_deg_ge2_bump_setup k hk hε with
    ⟨η, H, cU, cL, hη0, hη8, hη_up, hη_lo, hcU0, hcL0, hcU_le1, hcL_le1, happroxU, happroxL⟩
  set δ:ℝ:=min (1 / (4 * (d:ℝ))) (ε / (64 * (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_quarter : δ < 1 / 4 := by
    calc δ <= 1 / (4 * (d:ℝ)) := min_le_left _ _
      _ < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (2:ℝ) <= (d:ℝ) := by exact_mod_cast hp2
        linarith
  have hδ_le_12d : δ <= 1 / (2 * (d:ℝ)) := le_trans (min_le_left _ _) (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) < (d:ℝ) := Nat.cast_pos.mpr hp; linarith)
  set D:ℕ:=Nat.log 2 H + 2
  rcases card_bad_a_deg_ge_two hp2 k D hδ_pos hδ_lt_quarter with ⟨L_bad, hLbad_4, hBad_bound⟩
  set ν:ℝ:=δ / (2 * (((d - 1) ^ 2:ℕ):ℝ))
  have hν_pos : 0 < ν := by
    have : 1 <= (d - 1) ^ 2 := Nat.one_le_pow 2 (d - 1) (by omega)
    positivity
  rcases weyl_ineq d hp2 ν hν_pos with ⟨Cw, hCw_pos, hweyl⟩
  set N_freq:ℕ:=(2 * H + 1) ^ k
  have hNfreq_pos : 1 <= N_freq := Nat.one_le_pow k _ (by omega)
  set ε_w:ℝ:=(ε / (16 * (N_freq:ℝ))) ^ (2 ^ (d - 1))
  have hεw_pos : 0 < ε_w := by positivity
  set cT:ℝ:=ρ * c_lo / 2
  have hcT_pos : 0 < cT := by positivity
  rcases block_deg_ge2_thresholds (H := H) (L_bad := L_bad) hp2 hcd_pos hL0_4 hε hρ hclo_pos hδ_pos
    hδ_le_12d hCw_pos hεw_pos hcT_pos with ⟨L_big, hLbig_ge, hLbig⟩
  refine ⟨L_big, le_trans hL0_4 (le_trans (le_max_left _ _) hLbig_ge), ?_⟩
  intro L hL N_end hlo hhi hsubst
  have hL_L0 : L0 <= L := le_trans (le_max_left _ _) (le_trans hLbig_ge hL)
  have hL_Lbad : L_bad <= L := le_trans (le_max_right _ _) (le_trans hLbig_ge hL)
  have hL4 : 4 <= L := le_trans hL0_4 hL_L0
  have hLpos : 1 <= L := by omega
  have hL_pos_r : (0:ℝ) < (L:ℝ) := Nat.cast_pos.mpr hLpos
  have hgrow := hgrowth L hL_L0
  have hbig := hLbig L hL
  set n0 := nBlock p L
  set M_len := N_end - n0
  have hM_ge : ρ * c_lo * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) <= (M_len:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hgrow.2.1 hρ.le
    dsimp [M_len, n0]; linarith
  set Pred : ℕ -> Prop := fun n => ∀ u : Fin k, OMA.S_mo_501598.comp p (n + u) = (w u:ℕ)
  set n1 := min N_end (nBlock p (L + 1) - k)
  set t0 := n0 / L + 1
  set t1 := n1 / L
  set T := t1 - t0
  have hgap_r : 4 * (L:ℝ) + 2 * (k:ℝ) <= (1 / 2:ℝ) * (M_len:ℝ) :=
    le_trans hbig.1 (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      (mul_le_mul_of_nonneg_left hM_ge (by norm_num)))
  have hgap_eps : 4 * (L:ℝ) + 2 * (k:ℝ) <= (ε / 8) * (M_len:ℝ) :=
    le_trans hbig.1 (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left hM_ge (by positivity)))
  have hM_gt : 2 * L + k < M_len := by
    have : (2 * L + k:ℝ) < (M_len:ℝ) := by linarith
    exact_mod_cast this
  rcases block_trim_split Pred (n1 := n1) hLpos hlo (min_le_left _ _) (by dsimp [n1]; omega) hM_gt with
    ⟨hgap, hLT_le_nat, hM_le_nat, htrim_err⟩
  have hT_ge : cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ) <= (T:ℝ) := by
    have h4 : (M_len:ℝ) <= (L:ℝ) * (T:ℝ) + (2 * (L:ℝ) + (k:ℝ)) := by exact_mod_cast hM_le_nat
    rw [div_le_iff₀ hL_pos_r, mul_comm (T:ℝ)]; dsimp [cT]; nlinarith
  have hT_pos : 1 <= T := by
    have h1 : (0:ℝ) < cT * (2:ℝ) ^ ((L:ℝ) / (d:ℝ)) / (L:ℝ) := by positivity
    have h2 : (0:ℝ) < (T:ℝ) := lt_of_lt_of_le h1 hT_ge
    exact Nat.pos_of_ne_zero (by intro h; rw [h] at h2; simp at h2)
  have hT_le_2L : (T:ℝ) <= (2:ℝ) ^ L := by
    have h1 : T <= nBlock p (L + 1) := by
      have : T <= t1 := Nat.sub_le _ _; have : t1 <= n1 := Nat.div_le_self _ _
      have : n1 <= nBlock p (L + 1) := le_trans (min_le_left _ _) hhi; omega
    exact le_trans (by exact_mod_cast h1) (hgrow.2.2.2 hp2)
  have hLT_le_M : (L:ℝ) * (T:ℝ) <= (M_len:ℝ) := by exact_mod_cast hLT_le_nat
  have hp_t0_ge : champStart L <= p.eval (L * t0) := by
    have : n0 <= L * t0 := by
      have := Nat.lt_div_mul_add (a := n0) hLpos; dsimp [t0]; linarith [mul_comm L (n0 / L + 1)]
    exact (nBlock_le_iff hp L _).mp this
  set r_of : ℕ -> Fin k -> ℕ := fun a u => (p.eval (L * t0 + a + u) - champStart L) % L
  set isBad : ℕ -> Prop := fun a =>
    (∃ u : Fin k, (r_of a u:ℝ) < δ * (L:ℝ) ∨ (1 - δ) * (L:ℝ) < (r_of a u:ℝ)) ∨
    (∃ u v : Fin k, u < v ∧ Int.natAbs ((r_of a v:ℤ) - (r_of a u:ℤ)) <= D)
  classical
  set BadA := (range L).filter isBad
  set GoodA := (range L).filter (fun a => ¬ isBad a)
  have hBad_card : (BadA.card:ℝ) <= (ε / 16) * (L:ℝ) := by
    have h1 := hBad_bound L hL_Lbad t0 hp_t0_ge
    have hδ_le : δ <= ε / (64 * (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2)) := min_le_right _ _
    have hk_pos : (0:ℝ) < 6 * (k:ℝ) + 6 * (k:ℝ) ^ 2 := by positivity
    have hmul : (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2) * δ <= ε / 64 := by
      calc _ <= (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2) * (ε / (64 * (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hδ_le hk_pos.le
        _ = ε / 64 := by field_simp [hk_pos.ne']
    calc (BadA.card:ℝ) <= (6 * (k:ℝ) + 6 * (k:ℝ) ^ 2) * δ * (L:ℝ) := h1
      _ <= (ε / 64) * (L:ℝ) := mul_le_mul_of_nonneg_right hmul hL_pos_r.le
      _ <= (ε / 16) * (L:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hε]) hL_pos_r.le
  have hGood_err : ∀ a ∈ GoodA,
      |(((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) -
        (T:ℝ) / (2:ℝ) ^ k| <= (ε / 4) * (T:ℝ) := by
    intro a ha
    have haL : a < L := mem_range.mp (mem_filter.mp ha).1
    have hnotbad : ¬ isBad a := (mem_filter.mp ha).2
    have hr_bounds : ∀ u : Fin k, δ * (L:ℝ) <= (r_of a u:ℝ) ∧ (r_of a u:ℝ) <= (1 - δ) * (L:ℝ) := by
      intro u
      by_contra h
      apply hnotbad; left; refine ⟨u, ?_⟩; push Not at h; by_cases h1 : (r_of a u:ℝ) < δ * (L:ℝ)
      · exact Or.inl h1
      · exact Or.inr (h (le_of_not_gt h1))
    have hr_sep : ∀ u v : Fin k, u ≠ v -> D < Int.natAbs ((r_of a v:ℤ) - (r_of a u:ℤ)) := by
      intro u v huv
      by_contra hle; push Not at hle
      apply hnotbad; right
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨u, v, h, hle⟩
      · refine ⟨v, u, h, ?_⟩
        rw [show (r_of a u:ℤ) - (r_of a v:ℤ) = -((r_of a v:ℤ) - (r_of a u:ℤ)) by ring, Int.natAbs_neg]
        exact hle
    set j_of : Fin k -> ℕ := fun u => L - 1 - r_of a u
    have hr_pos : ∀ u : Fin k, 1 <= r_of a u ∧ r_of a u < L := by
      intro u
      have h1 := (hr_bounds u).1
      have h2 : (1:ℝ) <= (r_of a u:ℝ) := le_trans hbig.2.1 h1
      exact ⟨by exact_mod_cast h2, Nat.mod_lt _ hLpos⟩
    have hj_bounds : ∀ u : Fin k, δ * (L:ℝ) <= ((j_of u + 1:ℕ):ℝ) ∧ ((j_of u + 1:ℕ):ℝ) <= (1 - δ) * (L:ℝ) := by
      intro u
      have hru := hr_bounds u
      have hruL := (hr_pos u).2
      have heq : ((j_of u + 1:ℕ):ℝ) = (L:ℝ) - (r_of a u:ℝ) := by
        dsimp [j_of]; rw [show L - 1 - r_of a u + 1 = L - r_of a u by omega, Nat.cast_sub (le_of_lt hruL)]
      rw [heq]; constructor <;> linarith
    set pR : Polynomial ℝ := p.map (Nat.castRingHom ℝ)
    set X_poly : Fin k -> Polynomial ℝ := fun u =>
      C (1 / ((L:ℝ) * (2:ℝ) ^ (j_of u + 1))) *
        (pR.comp (C (L:ℝ) * X + C (((L * t0 + a + u:ℕ):ℝ))) -
          C (((champStart L + r_of a u:ℕ):ℝ))) -
      C ((w u:ℝ) / 2)
    have hX_deg : ∀ u : Fin k, (∀ m > d, (X_poly u).coeff m = 0) ∧
        (X_poly u).coeff d = (cd:ℝ) * (L:ℝ) ^ (d - 1) / (2:ℝ) ^ (j_of u + 1) := by
      intro u
      have hpR_deg : ∀ m > d, pR.coeff m = 0 := by
        intro m hm; simp [pR, coeff_map, coeff_eq_zero_of_natDegree_lt (show p.natDegree < m from hm)]
      have hpR_lead : pR.coeff d = (cd:ℝ) := by
        dsimp [pR, cd, d]; rw [coeff_map, coeff_natDegree]; rfl
      have hpc := poly_comp_linear_coeff pR hpR_deg (L:ℝ) (((L * t0 + a + u:ℕ):ℝ))
      constructor
      · intro m hm
        dsimp [X_poly]
        rw [coeff_sub, coeff_C_mul, coeff_sub, hpc.1 m hm,
          coeff_C, coeff_C, if_neg (by omega), if_neg (by omega)]
        ring
      · dsimp [X_poly]
        rw [coeff_sub, coeff_C_mul, coeff_sub, hpc.2, hpR_lead,
          coeff_C, coeff_C, if_neg (by omega), if_neg (by omega)]
        have hLd : (L:ℝ) ^ d = (L:ℝ) * (L:ℝ) ^ (d - 1) := by
          cases h : d with
          | zero => omega
          | succ m => simp [pow_succ']
        rw [hLd]; field_simp [hL_pos_r.ne']; ring
    have hPred_iff : ∀ t ∈ range T,
        Pred (L * (t0 + t) + a) ↔ ∀ u : Fin k, Int.fract ((X_poly u).eval (t:ℝ)) < 1 / 2 := by
      intro t ht
      have htT : t < T := mem_range.mp ht
      have ht_le : t0 <= t1 := Nat.le_of_mul_le_mul_left hgap hLpos
      apply forall_congr'
      intro u
      have hn_lo : n0 <= L * (t0 + t) + a + u := by
        have : n0 < L * t0 := by
          have := Nat.lt_div_mul_add (a := n0) hLpos; dsimp [t0]; linarith [mul_comm L (n0 / L + 1)]
        have := Nat.mul_le_mul_left L (Nat.le_add_right t0 t); omega
      have hn_hi : L * (t0 + t) + a + u < nBlock p (L + 1) := by
        have h1 : L * (t0 + t) + a < n1 := by
          have ht1 : t0 + t + 1 <= t1 := by dsimp [T] at htT; omega
          have h2 : L * (t0 + t + 1) <= L * t1 := Nat.mul_le_mul_left L ht1
          have h3 : L * t1 <= n1 := by rw [mul_comm]; exact Nat.div_mul_le_self n1 L
          linarith [mul_add L (t0 + t) 1]
        have hu : (u:ℕ) < k := u.isLt
        have hn1_hi : n1 <= nBlock p (L + 1) - k := min_le_right _ _
        omega
      have hp_lo : champStart L <= p.eval (L * (t0 + t) + a + u) := (nBlock_le_iff hp L _).mp hn_lo
      have hp_hi : p.eval (L * (t0 + t) + a + u) < champStart (L + 1) := (lt_nBlock_iff hp (L + 1) _).mp hn_hi
      have hmod_eq : (p.eval (L * (t0 + t) + a + u) - champStart L) % L = r_of a u := by
        have : NeZero L := ⟨by omega⟩
        have hcong : ((p.eval (L * (t0 + t) + a + u) : ℕ) : ZMod L) = ((p.eval (L * t0 + a + u) : ℕ) : ZMod L) := by
          have hm_eq : ((L * (t0 + t) + a + u:ℕ) : ZMod L) = ((L * t0 + a + u:ℕ) : ZMod L) := by
            push_cast; simp
          rw [← eval_map_natCast, <- eval_map_natCast, hm_eq]
        have hge_0 : champStart L <= p.eval (L * t0 + a + u) :=
          le_trans hp_t0_ge ((poly_eval_strictMono hp).monotone (by omega))
        have hsub_z : ((p.eval (L * (t0 + t) + a + u) - champStart L:ℕ) : ZMod L) =
            ((p.eval (L * t0 + a + u) - champStart L:ℕ) : ZMod L) := by
          rw [Nat.cast_sub hp_lo, Nat.cast_sub hge_0, hcong]
        have h1 := congrArg ZMod.val hsub_z
        simpa [ZMod.val_natCast, r_of] using h1
      set q_tu := (p.eval (L * (t0 + t) + a + u) - champStart L) / L
      have hq_eval : (X_poly u).eval (t:ℝ) = (q_tu:ℝ) / (2:ℝ) ^ (j_of u + 1) - (w u:ℝ) / 2 := by
        have hdiv_mod : L * q_tu + r_of a u = p.eval (L * (t0 + t) + a + u) - champStart L := by
          dsimp [q_tu]; rw [← hmod_eq]; exact Nat.div_add_mod _ L
        have hnat_eq : L * q_tu + (champStart L + r_of a u) = p.eval (L * (t0 + t) + a + u) := by omega
        have hreal_eq : (L:ℝ) * (q_tu:ℝ) = ((p.eval (L * (t0 + t) + a + u):ℕ):ℝ) -
            ((champStart L + r_of a u:ℕ):ℝ) := by
          have : (L:ℝ) * (q_tu:ℝ) + ((champStart L + r_of a u:ℕ):ℝ) =
              ((p.eval (L * (t0 + t) + a + u):ℕ):ℝ) := by exact_mod_cast hnat_eq
          linarith
        dsimp [X_poly, pR]
        simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X]
        have harg : (L:ℝ) * (t:ℝ) + ((L * t0 + a + u:ℕ):ℝ) =
            ((L * (t0 + t) + a + u:ℕ):ℝ) := by push_cast; ring
        rw [harg, eval_map_natCast, <- hreal_eq]
        field_simp [hL_pos_r.ne']
      unfold OMA.S_mo_501598.comp
      rw [champ_eq_of_mem_block_r_pos (by omega) hp_lo hp_hi (by rw [hmod_eq]; exact (hr_pos u).1)]
      rw [hmod_eq, hq_eval]
      exact bit_eq_iff_fract q_tu (j_of u) (w u)
    have hWeyl_freq := block_deg_ge2_weyl_freq hp2 hcd_pos hLpos hT_pos hδ_pos hCw_pos hcT_pos hε
      hweyl hT_ge hT_le_2L hbig.2.2 (r_of a) hr_pos hr_sep hj_bounds X_poly hX_deg
    have havg_up := block_deg_ge2_prod_avg hk hT_pos hε (fun t u => (X_poly u).eval (t:ℝ) - 1 / 4)
      hWeyl_freq (bump (1 / 4) η) cU (1 / 2 + η)
      (fun x => ⟨bump_nonneg _ _ _, bump_le_one _ _ _⟩) hcU0 hcU_le1 happroxU
    have havg_lo := block_deg_ge2_prod_avg hk hT_pos hε (fun t u => (X_poly u).eval (t:ℝ) - 1 / 4)
      hWeyl_freq (bump (1 / 4 - η) η) cL (1 / 2 - η)
      (fun x => ⟨bump_nonneg _ _ _, bump_le_one _ _ _⟩) hcL0 hcL_le1 happroxL
    have hcard_up : (((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) ≤
        ∑ t ∈ range T, ∏ u : Fin k, bump (1 / 4) η ((X_poly u).eval (t:ℝ) - 1 / 4) := by
      rw [card_filter, Nat.cast_sum]
      apply sum_le_sum; intro t ht
      split_ifs with hP
      · rw [hPred_iff t ht] at hP
        have h1prod : (1:ℝ) = ∏ _u : Fin k, (1:ℝ) := by simp
        rw [Nat.cast_one]
        conv_lhs => rw [h1prod]
        apply prod_le_prod (fun _ _ => zero_le_one)
        intro u _
        have := indicator_fract_le_bump hη0 ((X_poly u).eval (t:ℝ))
        rwa [if_pos (hP u)] at this
      · simp; exact prod_nonneg (fun u _ => bump_nonneg _ _ _)
    have hcard_lo : ∑ t ∈ range T, ∏ u : Fin k, bump (1 / 4 - η) η ((X_poly u).eval (t:ℝ) - 1 / 4) ≤
        (((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) := by
      rw [card_filter, Nat.cast_sum]
      apply sum_le_sum; intro t ht
      split_ifs with hP
      · rw [Nat.cast_one]
        exact (prod_le_prod (fun _ _ => bump_nonneg _ _ _) (fun _ _ => bump_le_one _ _ _)).trans (by simp)
      · rw [hPred_iff t ht] at hP
        push Not at hP
        rcases hP with ⟨u0, hu0⟩
        have hzero : bump (1 / 4 - η) η ((X_poly u0).eval (t:ℝ) - 1 / 4) = 0 := by
          have h1 := bump_le_indicator_fract hη0 (by linarith only [hη8]) ((X_poly u0).eval (t:ℝ))
          rw [if_neg (not_lt.mpr hu0)] at h1
          exact le_antisymm h1 (bump_nonneg _ _ _)
        rw [Nat.cast_zero, prod_eq_zero (mem_univ u0) hzero]
    have hhalf_pow : (1 / 2:ℝ) ^ k * (T:ℝ) = (T:ℝ) / (2:ℝ) ^ k := by
      rw [one_div, inv_pow, inv_mul_eq_div]
    rw [abs_le] at havg_up havg_lo ⊢
    constructor
    · have h1 : (1 / 2 - η) ^ k * (T:ℝ) - (ε / 8) * (T:ℝ) ≤
          (((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) := by linarith only [hcard_lo, havg_lo.1]
      have h2 : ((1 / 2:ℝ) ^ k - (1 / 2 - η) ^ k) * (T:ℝ) <= (ε / 16) * (T:ℝ) :=
        mul_le_mul_of_nonneg_right hη_lo (Nat.cast_nonneg T)
      have hT0 : (0:ℝ) <= ε * (T:ℝ) := by positivity
      linarith only [h1, h2, hhalf_pow, hT0]
    · have h1 : (((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) ≤
          (1 / 2 + η) ^ k * (T:ℝ) + (ε / 8) * (T:ℝ) := by linarith only [hcard_up, havg_up.2]
      have h2 : ((1 / 2 + η) ^ k - (1 / 2:ℝ) ^ k) * (T:ℝ) <= (ε / 16) * (T:ℝ) :=
        mul_le_mul_of_nonneg_right hη_up (Nat.cast_nonneg T)
      have hT0 : (0:ℝ) <= ε * (T:ℝ) := by positivity
      linarith only [h1, h2, hhalf_pow, hT0]
  set fA : ℕ -> ℝ := fun a => (((range T).filter (fun t => Pred (L * (t0 + t) + a))).card:ℝ) - (T:ℝ) / (2:ℝ) ^ k
  have hsum_a : |∑ a ∈ range L, fA a| <= (ε / 2) * ((L:ℝ) * (T:ℝ)) := by
    have hpart : range L = GoodA ∪ BadA := by
      ext a; simp only [GoodA, BadA, mem_union, mem_filter]
      by_cases h : isBad a <;> simp [h]
    have hdisj : Disjoint GoodA BadA := disjoint_left.mpr (fun a h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2)
    rw [hpart, sum_union hdisj]
    have hg_sum : |∑ a ∈ GoodA, fA a| <= (ε / 4) * ((L:ℝ) * (T:ℝ)) := by
      calc _ <= ∑ a ∈ GoodA, |fA a| := abs_sum_le_sum_abs _ _
        _ <= ∑ _a ∈ GoodA, (ε / 4) * (T:ℝ) := sum_le_sum hGood_err
        _ = (GoodA.card:ℝ) * ((ε / 4) * (T:ℝ)) := by simp
        _ <= (L:ℝ) * ((ε / 4) * (T:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])) (by positivity)
        _ = (ε / 4) * ((L:ℝ) * (T:ℝ)) := by ring
    have hb_sum : |∑ a ∈ BadA, fA a| <= (ε / 16) * ((L:ℝ) * (T:ℝ)) := by
      calc _ <= ∑ a ∈ BadA, |fA a| := abs_sum_le_sum_abs _ _
        _ <= ∑ _a ∈ BadA, (T:ℝ) := sum_le_sum fun a _ =>
            abs_card_sub_div_le ((card_filter_le _ _).trans (by rw [card_range]))
        _ = (BadA.card:ℝ) * (T:ℝ) := by simp
        _ <= ((ε / 16) * (L:ℝ)) * (T:ℝ) := mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg T)
        _ = (ε / 16) * ((L:ℝ) * (T:ℝ)) := by ring
    have hpos : (0:ℝ) <= ε * ((L:ℝ) * (T:ℝ)) := by positivity
    linarith only [abs_add_le (∑ a ∈ GoodA, fA a) (∑ a ∈ BadA, fA a), hg_sum, hb_sum, hpos]
  have h1 : (ε / 2) * ((L:ℝ) * (T:ℝ)) <= (ε / 2) * (M_len:ℝ) :=
    mul_le_mul_of_nonneg_left hLT_le_M (by positivity)
  have hMpos : (0:ℝ) <= ε * (M_len:ℝ) := by positivity
  linarith only [htrim_err, hsum_a, hgap_eps, h1, hMpos]
lemma block_equidist {p : Polynomial ℕ} (hp : 0 < p.natDegree) (k:ℕ) (hk : 1 <= k)
    (w : Fin k -> Fin 2) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ L1 : ℕ, 4 <= L1 ∧ ∀ L ≥ L1, ∀ N_end : ℕ,
      nBlock p L <= N_end -> N_end <= nBlock p (L + 1) →
      ρ * ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) <= ((N_end - nBlock p L:ℕ):ℝ) →
      |(((Ico (nBlock p L) N_end).filter
          (fun n => ∀ u : Fin k, OMA.S_mo_501598.comp p (n + u) = (w u:ℕ))).card:ℝ) -
        ((N_end - nBlock p L:ℕ):ℝ) / (2:ℝ) ^ k| <= ε * ((N_end - nBlock p L:ℕ):ℝ) := by
  by_cases hp1 : p.natDegree = 1
  · exact block_equidist_deg1 hp1 k hk w hε hρ
  · exact block_equidist_deg_ge_two (by omega) k hk w hε hρ
theorem main_proof : type_of% @OMA.S_mo_501598.main := by
  intro p hp k w
  by_cases hk0 : k = 0
  · subst hk0
    simp only [IsEmpty.forall_iff, filter_true, card_range, pow_zero, div_one]
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hNpos, dist_self]
    exact hε
  have hk : 1 <= k := by omega
  set Pred : ℕ -> Prop := fun n => ∀ u : Fin k, OMA.S_mo_501598.comp p (n + u) = (w u:ℕ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε':ℝ:=ε / 4
  have hε'_pos : 0 < ε' := by positivity
  set ρ:ℝ:=min 1 (ε' / 5)
  have hρ_pos : 0 < ρ := by positivity
  rcases nBlock_growth hp with ⟨L0, c_lo, hL0_4, hclo_pos, hgrowth⟩
  rcases block_equidist hp k hk w hε'_pos hρ_pos with ⟨L1, hL1_4, hblock⟩
  set L_star := max L0 L1
  have hLstar_4 : 4 <= L_star := le_trans hL0_4 (le_max_left _ _)
  set N0:ℕ:=max (nBlock p L_star + 1) (Nat.ceil ((nBlock p L_star:ℝ) / ε') + 1)
  refine ⟨N0, ?_⟩
  intro N hN
  have hN_pos : 1 <= N := by
    have : nBlock p L_star + 1 <= N := le_trans (le_max_left _ _) hN
    omega
  have hN_r_pos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge_star : nBlock p L_star <= N := by
    have : nBlock p L_star + 1 <= N := le_trans (le_max_left _ _) hN
    omega
  have hex_LN : ∃ LN ≥ L_star, nBlock p LN <= N ∧ N < nBlock p (LN + 1) := by
    have hex_upper : ∃ L ≥ L_star, N < nBlock p L := by
      set B := p.eval N + 1
      refine ⟨max L_star (B + 4), le_max_left _ _, ?_⟩
      rw [lt_nBlock_iff hp]
      unfold champStart
      have hL4 : B + 4 <= max L_star (B + 4) := le_max_right _ _
      have hpow : B + 1 <= 2 ^ (max L_star (B + 4) - 1) :=
        le_trans (by omega : B + 1 <= max L_star (B + 4) - 1) (le_of_lt Nat.lt_two_pow_self)
      have h1 : 1 <= max L_star (B + 4) - 2 := by omega
      have hB : p.eval N < B := by dsimp [B]; omega
      nlinarith
    classical
    set L_min := Nat.find hex_upper
    have hspec : L_star <= L_min ∧ N < nBlock p L_min := Nat.find_spec hex_upper
    have hgt_star : L_star < L_min := by
      by_contra hle
      have heq : L_min = L_star := by omega
      rw [heq] at hspec
      omega
    refine ⟨L_min - 1, by omega, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have := Nat.find_min hex_upper (show L_min - 1 < L_min by omega)
      exact this ⟨by omega, hlt⟩
    · rw [Nat.sub_add_cancel (by omega)]; exact hspec.2
  rcases hex_LN with ⟨LN, hLN_ge, hLN_lo, hLN_hi⟩
  have hdecomp : ((range N).filter Pred).card =
      ((range (nBlock p L_star)).filter Pred).card +
      (∑ L ∈ Ico L_star LN, ((Ico (nBlock p L) (nBlock p (L + 1))).filter Pred).card) +
      ((Ico (nBlock p LN) N).filter Pred).card := by
    have hpart : ∀ M : ℕ, L_star <= M →
        ((range (nBlock p M)).filter Pred).card =
        ((range (nBlock p L_star)).filter Pred).card +
        ∑ L ∈ Ico L_star M, ((Ico (nBlock p L) (nBlock p (L + 1))).filter Pred).card := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        have hIco_succ : Ico L_star (M + 1) = insert M (Ico L_star M) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco_succ, sum_insert (by simp), add_left_comm, <- ih]
        have hmono : nBlock p M <= nBlock p (M + 1) := nBlock_mono hp (by omega)
        have hu : range (nBlock p (M + 1)) =
            range (nBlock p M) ∪ Ico (nBlock p M) (nBlock p (M + 1)) := by
          ext x; simp only [mem_range, mem_union, mem_Ico]; omega
        rw [hu, filter_union, card_union_of_disjoint, add_comm]
        · rw [disjoint_left]
          intro x h1 h2; have := mem_range.mp (mem_filter.mp h1).1; have := mem_Ico.mp (mem_filter.mp h2).1; omega
    have hu_top : range N = range (nBlock p LN) ∪ Ico (nBlock p LN) N := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hu_top, filter_union, card_union_of_disjoint, hpart LN hLN_ge]
    rw [disjoint_left]
    intro x h1 h2; have := mem_range.mp (mem_filter.mp h1).1; have := mem_Ico.mp (mem_filter.mp h2).1; omega
  have hN_decomp : (N:ℝ) =
      (nBlock p L_star:ℝ) +
      (∑ L ∈ Ico L_star LN, ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ)) +
      ((N - nBlock p LN:ℕ):ℝ) := by
    have htel : ∀ M : ℕ, L_star <= M →
        (nBlock p M:ℝ) = (nBlock p L_star:ℝ) +
          ∑ L ∈ Ico L_star M, ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        have hIco_succ : Ico L_star (M + 1) = insert M (Ico L_star M) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco_succ, sum_insert (by simp), add_left_comm, <- ih, Nat.cast_sub (nBlock_mono hp (by omega))]
        ring
    rw [← htel LN hLN_ge, Nat.cast_sub hLN_lo]; ring
  have herr1 : |(((range (nBlock p L_star)).filter Pred).card:ℝ) -
      (nBlock p L_star:ℝ) / (2:ℝ) ^ k| <= ε' * (N:ℝ) := by
    have h3 : (nBlock p L_star:ℝ) <= ε' * (N:ℝ) := by
      have hceil : (nBlock p L_star:ℝ) / ε' <= (N:ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) hN; omega))
      rwa [div_le_iff₀ hε'_pos, mul_comm] at hceil
    exact le_trans (abs_card_sub_div_le ((card_filter_le _ _).trans (by rw [card_range]))) h3
  have herr2 : |∑ L ∈ Ico L_star LN,
      ((((Ico (nBlock p L) (nBlock p (L + 1))).filter Pred).card:ℝ) -
        ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) / (2:ℝ) ^ k)| <= ε' * (N:ℝ) := by
    calc _ <= ∑ L ∈ Ico L_star LN,
          |(((Ico (nBlock p L) (nBlock p (L + 1))).filter Pred).card:ℝ) -
            ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) / (2:ℝ) ^ k| := abs_sum_le_sum_abs _ _
      _ <= ∑ L ∈ Ico L_star LN, ε' * ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) := by
          apply sum_le_sum; intro L hL
          have hL_ge : L_star <= L := (mem_Ico.mp hL).1
          apply hblock L (le_trans (le_max_right _ _) hL_ge) (nBlock p (L + 1))
            (nBlock_mono hp (by omega)) le_rfl
          have hρ_le1 : ρ <= 1 := min_le_left _ _
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) hρ_le1
      _ = ε' * ∑ L ∈ Ico L_star LN, ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) := by
          rw [← mul_sum]
      _ <= ε' * (N:ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hε'_pos.le
          linarith [Nat.cast_nonneg (α := ℝ) (nBlock p L_star), Nat.cast_nonneg (α := ℝ) (N - nBlock p LN)]
  have herr3 : |(((Ico (nBlock p LN) N).filter Pred).card:ℝ) -
      ((N - nBlock p LN:ℕ):ℝ) / (2:ℝ) ^ k| <= ε' * (N:ℝ) := by
    by_cases hsmall : ((N - nBlock p LN:ℕ):ℝ) <= ε' * (N:ℝ)
    · exact le_trans (abs_card_sub_div_le ((card_filter_le _ _).trans (by rw [Nat.card_Ico]))) hsmall
    · push Not at hsmall
      have hgrow_LN := hgrowth LN (le_trans (le_max_left _ _) hLN_ge)
      have hsubst : ρ * ((nBlock p (LN + 1) - nBlock p LN:ℕ):ℝ) <= ((N - nBlock p LN:ℕ):ℝ) := by
        have h1 : ((nBlock p (LN + 1) - nBlock p LN:ℕ):ℝ) <= 5 * (nBlock p LN:ℝ) := by
          have : nBlock p (LN + 1) - nBlock p LN <= nBlock p (LN + 1) := Nat.sub_le _ _
          exact_mod_cast le_trans this hgrow_LN.1
        have h2 : (nBlock p LN:ℝ) <= (N:ℝ) := by exact_mod_cast hLN_lo
        have hρ_le : ρ <= ε' / 5 := min_le_right _ _
        nlinarith
      have hb := hblock LN (le_trans (le_max_right _ _) hLN_ge) N hLN_lo (le_of_lt hLN_hi) hsubst
      have hle_N : ((N - nBlock p LN:ℕ):ℝ) <= (N:ℝ) := by exact_mod_cast Nat.sub_le N _
      exact le_trans hb (mul_le_mul_of_nonneg_left hle_N hε'_pos.le)
  rw [dist_eq]
  have hdiff_eq : ((((range N).filter Pred).card:ℝ) / (N:ℝ)) - 1 / (2:ℝ) ^ k =
      ((((range N).filter Pred).card:ℝ) - (N:ℝ) / (2:ℝ) ^ k) / (N:ℝ) := by
    field_simp [hN_r_pos.ne']
  rw [hdiff_eq, abs_div, abs_of_pos hN_r_pos, div_lt_iff₀ hN_r_pos]
  set E1 : ℝ := (((range (nBlock p L_star)).filter Pred).card:ℝ) - (nBlock p L_star:ℝ) / (2:ℝ) ^ k
  set E2 : ℝ := ∑ L ∈ Ico L_star LN,
    ((((Ico (nBlock p L) (nBlock p (L + 1))).filter Pred).card:ℝ) - ((nBlock p (L + 1) - nBlock p L:ℕ):ℝ) / (2:ℝ) ^ k)
  set E3 : ℝ := (((Ico (nBlock p LN) N).filter Pred).card:ℝ) - ((N - nBlock p LN:ℕ):ℝ) / (2:ℝ) ^ k
  have hnum_eq : (((range N).filter Pred).card:ℝ) - (N:ℝ) / (2:ℝ) ^ k = E1 + E2 + E3 := by
    have hcast : (((range N).filter Pred).card:ℝ) =
        (((range (nBlock p L_star)).filter Pred).card:ℝ) +
        (∑ L ∈ Ico L_star LN, (((Ico (nBlock p L) (nBlock p (L + 1))).filter Pred).card:ℝ)) +
        (((Ico (nBlock p LN) N).filter Pred).card:ℝ) := by exact_mod_cast hdecomp
    dsimp [E1, E2, E3]; rw [hcast, hN_decomp, sum_sub_distrib, <- sum_div]; ring
  rw [hnum_eq]
  have htri : |E1 + E2 + E3| <= 3 * ε' * (N:ℝ) := by
    linarith [abs_add_le (E1 + E2) E3, abs_add_le E1 E2, herr1, herr2, herr3]
  have h34 : 3 * ε' * (N:ℝ) < ε * (N:ℝ) := by dsimp [ε']; nlinarith
  exact lt_of_le_of_lt htri h34
end OMA_mo_501598_proof
theorem OMA.solution : type_of% @OMA.S_mo_501598.main :=
  OMA_mo_501598_proof.main_proof
