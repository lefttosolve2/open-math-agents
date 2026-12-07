import FormalConjectures.ErdosProblems.«326»

/-! Cassels's additive basis of order 2 with a_n / n^2 → (1/54)^2. -/

open Filter Finset Nat
open scoped Topology

theorem OMA.solution : type_of% @Erdos326.erdos_326.variants.eq := by
  classical
  let grid (n : ℕ) : Prop := n < 4 ∨ ∃ k : ℕ, (2 ^ k) ^ 2 ≤ n ∧ n ≤ 16 * (2 ^ k) ^ 2 ∧ (2 ^ k ∣ n ∨ 2 ^ k + 1 ∣ n)
  have hv (n : ℕ) : ∃ a b, grid a ∧ grid b ∧ a + b = n := by
    by_cases h : n < 4
    · exact ⟨0, n, Or.inl (by decide), Or.inl h, by omega⟩
    let k := Nat.log 4 (n / 4); let d := 2 ^ k
    have hp : 0 < d := by positivity
    have hd : 4 ^ k = d ^ 2 := pow_right_comm 2 2 k
    have hl0 : d ^ 2 ≤ n / 4 := hd ▸ pow_log_le_self 4 (by omega)
    have hh0 : n / 4 < d ^ 2 * 4 := by rw [← hd, ← pow_succ]; exact lt_pow_succ_log_self (by decide) _
    let r := n % d; have hr : r < d := mod_lt _ hp
    let b := (d + r) * (d + 1)
    have hb : b ≤ 3 * d ^ 2 := by
      dsimp [b]; nlinarith [Nat.mul_le_mul_right (d + 1) (by omega : r + 1 ≤ d), Nat.mul_self_le_mul_self hp]
    have hb' : d ^ 2 ≤ b := by dsimp [b]; nlinarith
    have hmd0 : b % d = r := by
      rw [show b = r + (d + r + 1) * d by dsimp [b]; ring, add_mul_mod_self_right, mod_eq_of_lt hr]
    dsimp [d] at *
    exact ⟨n - b, b, Or.inr ⟨k, by omega, by omega, Or.inl ((modEq_iff_dvd' (by omega)).1 hmd0)⟩,
      Or.inr ⟨k, hb', by omega, Or.inr (dvd_mul_left _ _)⟩, by omega⟩
  have hn (m : ℕ) (hm : 54 ≤ m) : ∃ e : Fin 54 ↪o ℕ,
      (∀ i, e i ∈ Ico (m ^ 2) ((m + 1) ^ 2)) ∧
      ∀ n ∈ Ico (m ^ 2) ((m + 1) ^ 2), grid n → n ∈ Set.range e := by
    let T := Ico (m ^ 2) ((m + 1) ^ 2); let S := T.filter grid
    have hs : S.card ≤ 54 := by
      have hr (n : S) : ∃ (k : ℕ) (t : Fin 2) (q : ℕ), 2 ^ k ≤ m ∧ m ≤ 4 * 2 ^ k ∧ n.1 = (2 ^ k + t.1) * q := by
        obtain ⟨hnT, hg⟩ := mem_filter.1 n.2
        obtain ⟨hn, hn'⟩ := mem_Ico.1 hnT
        rcases hg with h | ⟨k, h1, h2, hd⟩
        · nlinarith
        have hk := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left two_ne_zero).1 (h1.trans_lt hn'))
        have hk' : m ≤ 4 * 2 ^ k := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by linarith)
        rcases hd with ⟨q, hq⟩ | ⟨q, hq⟩
        exacts [⟨k, 0, q, hk, hk', hq⟩, ⟨k, 1, q, hk, hk', hq⟩]
      choose k t q hk hk' he using hr
      simpa using Fintype.card_le_of_injective (fun n : S => (Fin.ofNat 3 (k n), t n, Fin.ofNat 9 (q n))) fun a b h => by
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at h
        obtain ⟨h1, h2, h3⟩ := h
        have h4 (x y : S) : k x ≤ k y + 2 :=
          (Nat.pow_le_pow_iff_right one_lt_two).1 (by rw [pow_add]; linarith [hk x, hk' y])
        have e : k a = k b := by have := h4 a b; have := h4 b a; omega
        have ha := he a; have hb := he b; rw [e, h2] at ha
        obtain ⟨ha1, ha2⟩ := mem_Ico.1 (mem_filter.1 a.2).1
        obtain ⟨hb1, hb2⟩ := mem_Ico.1 (mem_filter.1 b.2).1
        have := hk' b; have : 0 < 2 ^ k b + (t b).1 := by positivity
        have : q a < q b + 9 := by nlinarith
        have : q b < q a + 9 := by nlinarith
        exact Subtype.ext (by rw [ha, hb]; congr 1; omega)
    obtain ⟨U, hSU, hUT, hcard⟩ :=
      exists_subsuperset_card_eq (filter_subset grid T) hs (by simp [T, add_sq]; omega)
    exact ⟨U.orderEmbOfFin hcard, fun i => hUT (U.orderEmbOfFin_mem hcard i), fun n hn hg => by
      rw [range_orderEmbOfFin]; exact hSU (mem_filter.2 ⟨hn, hg⟩)⟩
  choose e he he' using hn
  let a (n : ℕ) := if h : 2916 ≤ n then e (n / 54) (by omega) ⟨n % 54, mod_lt _ (by decide)⟩ else n
  have hbd (n : ℕ) (hn : 2916 ≤ n) : (n / 54) ^ 2 ≤ a n ∧ a n < (n / 54 + 1) ^ 2 := by
    simp only [a, dif_pos hn]; exact mem_Ico.1 (he _ _ _)
  have hm1 : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    by_cases hn : 2916 ≤ n
    · have hs : 2916 ≤ n + 1 := by omega
      by_cases hq : n / 54 = (n + 1) / 54
      · simp only [a, dif_pos hn, dif_pos hs]; generalize_proofs; simp only [← hq]
        exact (e _ _).strictMono (show n % 54 < (n + 1) % 54 by omega)
      · exact (hbd n hn).2.trans_le ((Nat.pow_le_pow_left (by omega) 2).trans (hbd _ hs).1)
    · by_cases hs : 2916 ≤ n + 1
      · have heq : n = 2915 := by omega
        subst heq
        simpa [a, -Nat.reduceDiv] using lt_of_lt_of_le (by decide) (hbd 2916 (by decide)).1
      · simp [a, hn, hs]
  have hg (x : ℕ) (hx : grid x) : x ∈ Set.range a := by
    by_cases h : 2916 ≤ x
    · let m := Nat.sqrt x
      have hm : 54 ≤ m := Nat.le_sqrt'.2 h
      obtain ⟨i, hi⟩ := he' m hm x (mem_Ico.2 ⟨Nat.sqrt_le' x, Nat.lt_succ_sqrt' x⟩) hx
      refine ⟨m * 54 + i.1, ?_⟩
      have := i.2
      simpa only [a, dif_pos (by omega : 2916 ≤ m * 54 + i.1), (by omega : (m * 54 + i.1) / 54 = m),
        (by omega : (m * 54 + i.1) % 54 = i.1)] using hi
    · exact ⟨x, by simp [a, h]⟩
  refine ⟨a, hm1, Set.isAddBasisOfOrder_two_iff.2 fun n =>
    let ⟨x, y, hx, hy, hxy⟩ := hv n; ⟨x, hg x hx, y, hg y hy, hxy⟩, (1 / 54 : ℝ) ^ 2, by norm_num, ?_⟩
  let q (n : ℕ) : ℝ := (n / 54 : ℕ)
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hq : Tendsto (fun n : ℕ => q n / n) atTop (𝓝 (1 / 54)) := by
    simpa only [q, Function.comp_def, one_div_mul_eq_div, Nat.floor_div_ofNat,
      Nat.floor_natCast] using
      (tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 54)).comp
        tendsto_natCast_atTop_atTop
  have hq' : Tendsto (fun n : ℕ => (q n + 1) / n) atTop (𝓝 (1 / 54)) := by
    simpa only [add_div, add_zero] using hq.add hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hq.pow 2) (hq'.pow 2) ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 2916] with n hn <;> rw [div_pow] <;> gcongr <;> dsimp [q]
  · exact_mod_cast (hbd n hn).1
  · exact_mod_cast (hbd n hn).2.le
