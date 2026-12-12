import OMAReductions.R_oeis_a005434_R1

/-!
Short basic periods are represented by primitive cyclic blocks. All periods
with overlap at least one full block are multiples of the block length.
The remaining periods are determined by short overlaps modulo that length.
-/

namespace OMA.R_oeis_a005434_R1_H1_R1

open Finset OMA.S_oeis_a005434

/-- The finite initial range, computed using blocks of at most half the word length. -/
def H1 : Prop :=
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let count (p r : ℕ) :=
    (((univ : Finset (Fin p → Bool)).filter fun b =>
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)).image
        fun b => (Ioo 0 p).filter fun l =>
          ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))).card
  let total (n : ℕ) := ∑ p ∈ Icc 1 (n / 2), count p (n % p)
  ∀ k : ℕ, k < 12 →
    (total (2*k+2) : ℤ) - total (2*k+1) < (total (2*k+14) : ℤ) - total (2*k+13)

/-- Beyond the initial range, the periods dividing 12 have canceled. -/
def H2 : Prop :=
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let count (p r : ℕ) :=
    (((univ : Finset (Fin p → Bool)).filter fun b =>
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)).image
        fun b => (Ioo 0 p).filter fun l =>
          ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))).card
  let total (n : ℕ) := ∑ p ∈ (Icc 1 (n / 2)).filter (fun p => ¬ p ∣ 12), count p (n % p)
  ∀ k : ℕ, 12 ≤ k →
    (total (2*k+2) : ℤ) - total (2*k+1) < (total (2*k+14) : ℤ) - total (2*k+13)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1600 in
theorem main : H1 → H2 → OMA.R_oeis_a005434_R1.H1 := by
  classical
  intro early late
  let signatures (n : ℕ) := univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) : ℕ := (insert n (s.erase 0)).min' (by simp)
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let primitive {p : ℕ} (b : Fin p → Bool) :=
    ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)
  let border {p : ℕ} (r : ℕ) (b : Fin p → Bool) :=
    (Ioo 0 p).filter fun l =>
      ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))
  let blocks (p : ℕ) := (univ : Finset (Fin p → Bool)).filter primitive
  let count (p r : ℕ) := ((blocks p).image (border r)).card
  let extend (n : ℕ) {p : ℕ} (b : Fin p → Bool) := fun i : Fin n => c p b i
  have cmod {p i j : ℕ} {b : Fin p → Bool} (h : i % p = j % p) :
      c p b i = c p b j := by
    by_cases hp : 0 < p
    · simp only [c, dif_pos hp]
      exact congrArg b (Fin.ext h)
    · simp [c, hp]
  have mem_sig {n : ℕ} (w : Fin n → Bool) (q : ℕ) :
      q ∈ autocorrelation w ↔ q < n ∧
        ∀ j : ℕ, ∀ h : j + q < n, w ⟨j, by omega⟩ = w ⟨j + q, h⟩ := by
    simp only [autocorrelation, mem_filter, mem_range]
    constructor
    · rintro ⟨hq, hw⟩
      exact ⟨hq, fun j hj => hw ⟨j, by omega⟩ hj⟩
    · rintro ⟨hq, hw⟩
      exact ⟨hq, fun j hj => hw j.val hj⟩
  have mem_basic {n p : ℕ} {s : Finset ℕ} (hp : 0 < p) (hpn : p < n) :
      basic n s = p ↔ p ∈ s ∧ ∀ q ∈ s, 0 < q → p ≤ q := by
    constructor
    · intro h
      have hb := min'_mem (insert n (s.erase 0)) (by simp : (insert n (s.erase 0)).Nonempty)
      change basic n s ∈ insert n (s.erase 0) at hb
      rw [h] at hb
      exact ⟨(mem_erase.mp ((mem_insert.mp hb).resolve_left (by omega))).2,
        fun q hq hq0 => h ▸ min'_le _ q (mem_insert_of_mem (mem_erase.mpr ⟨by omega, hq⟩))⟩
    · rintro ⟨h, hl⟩
      apply le_antisymm
      · exact min'_le _ p (mem_insert_of_mem (mem_erase.mpr ⟨by omega, h⟩))
      · apply le_min'
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · omega
        exact hl q (mem_erase.mp hq).2 (by have := (mem_erase.mp hq).1; omega)
  have period_iff {p n q : ℕ} {b : Fin p → Bool} (hp : 0 < p) (hn : p ≤ n)
      (hq : q + p ≤ n) (hqn : q < n) (hb : primitive b) :
      q ∈ autocorrelation (extend n b) ↔ p ∣ q := by
    rw [mem_sig, and_iff_right hqn]
    constructor
    · intro hall
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra hz
      let t : Fin p := ⟨q % p, Nat.mod_lt q hp⟩
      obtain ⟨i, hi⟩ := hb t (by dsimp [t]; omega)
      apply hi
      change c p b i.val = c p b (i.val + q % p)
      have he := hall i.val (by have := i.isLt; omega)
      exact he.trans (cmod (by rw [Nat.add_mod_mod]))
    · intro h j _
      exact cmod (by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod])
  have from_block {p n : ℕ} {b : Fin p → Bool} (hp : 0 < p) (hn : 2*p ≤ n) :
      basic n (autocorrelation (extend n b)) = p ↔ primitive b := by
    rw [mem_basic hp (by omega)]
    constructor
    · rintro ⟨_, h⟩ t ht
      by_contra! hh
      have get : ∀ j : ℕ, c p b j = c p b (j + t.val) := by
        intro j
        let i : Fin p := ⟨j % p, Nat.mod_lt j hp⟩
        exact (cmod (Nat.mod_mod _ _).symm).trans
          ((hh i).trans (cmod (by show (j % p + t.val) % p = _; rw [Nat.mod_add_mod])))
      have hm : t.val ∈ autocorrelation (extend n b) :=
        (mem_sig _ _).2 ⟨by have := t.isLt; omega, fun j _ => get j⟩
      have := h t.val hm ht
      have := t.isLt
      omega
    · intro hb
      refine ⟨(period_iff hp (by omega) (by omega) (by omega) hb).2 (dvd_refl p), ?_⟩
      intro q hq hq0
      by_contra! hlt
      have hd : p ∣ q := (period_iff hp (by omega) (by omega) (by omega) hb).1 hq
      exact (not_le.mpr hlt) (Nat.le_of_dvd hq0 hd)
  have image_blocks {p n : ℕ} (hp : 0 < p) (hn : 2*p ≤ n) :
      ((signatures n).filter fun s => basic n s = p) =
        (blocks p).image (fun b => autocorrelation (extend n b)) := by
    ext s
    simp only [signatures, mem_filter, mem_image, mem_univ, true_and, blocks]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      let b (i : Fin p) := w ⟨i.val, by have := i.isLt; omega⟩
      have hper := (mem_sig w p).1 ((mem_basic hp (by omega)).1 h).1
      have same : ∀ j : ℕ, ∀ hj : j < n, w ⟨j, hj⟩ = c p b j := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          by_cases hjp : j < p
          · simp [c, b, hp, Nat.mod_eq_of_lt hjp]
          · have e : j - p + p = j := by omega
            have eq := hper.2 (j-p) (by omega)
            have ei := ih (j-p) (by omega) (by omega)
            rw [show (⟨j-p+p, _⟩ : Fin n) = ⟨j, hj⟩ from Fin.ext e] at eq
            exact eq.symm.trans (ei.trans (cmod (by nth_rw 2 [← e]; rw [Nat.add_mod_right])))
      have he : extend n b = w := funext fun i => (same i.val i.isLt).symm
      exact ⟨b, (from_block hp hn).1 (he ▸ h), by rw [he]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨extend n b, rfl⟩, (from_block hp hn).2 hb⟩
  have mem_border {n p l : ℕ} {b : Fin p → Bool} (hp : 0 < p) (hn : 2*p ≤ n)
      (hl : 0 < l) (hlp : l < p) :
      l ∈ border (n % p) b ↔ n - l ∈ autocorrelation (extend n b) := by
    have e : n - l + p = p * (n / p) + (n % p + p - l) := by
      have := Nat.mod_add_div n p
      omega
    have shift : ∀ j : ℕ, c p b (j + (n-l)) = c p b (j + (n % p + p - l)) := by
      intro j
      apply cmod
      calc
        (j + (n-l)) % p = (j + (n-l) + p) % p := by rw [Nat.add_mod_right]
        _ = (j + (n % p + p - l) + (n / p) * p) % p := by
          rw [Nat.add_assoc, e, Nat.mul_comm p (n / p)]
          congr 1
          omega
        _ = _ := by rw [Nat.add_mul_mod_self_right]
    simp only [border, mem_filter, mem_Ioo, hl, hlp, and_self, true_and,
      mem_sig, show n-l<n by omega, extend]
    constructor
    · intro h j hj
      have hjl : j < l := by omega
      exact (h ⟨j, by omega⟩ hjl).trans (shift j).symm
    · intro h i hi
      exact (h i.val (by omega)).trans (shift i.val)
  have card_blocks {p n : ℕ} (hp : 0 < p) (hn : 2*p ≤ n) :
      ((signatures n).filter fun s => basic n s = p).card = count p (n % p) := by
    rw [image_blocks hp hn]
    let project (s : Finset ℕ) := (Ioo 0 p).filter fun l => n-l ∈ s
    have project_sig (b : Fin p → Bool) : project (autocorrelation (extend n b)) = border (n%p) b := by
      ext l
      by_cases hl : 0 < l ∧ l < p
      · simpa [project, mem_filter, mem_Ioo, hl] using (mem_border hp hn hl.1 hl.2 (b := b)).symm
      · simp [project, border, mem_filter, mem_Ioo, hl]
    have hinj : Set.InjOn project ↑((blocks p).image fun b => autocorrelation (extend n b)) := by
      intro s hs t ht h
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hs)
      obtain ⟨d, hd, rfl⟩ := mem_image.mp (mem_coe.mp ht)
      have hbp := (mem_filter.mp hb).2
      have hdp := (mem_filter.mp hd).2
      ext q
      by_cases hqn : q < n
      · by_cases hqp : q+p ≤ n
        · rw [period_iff hp (by omega) hqp hqn hbp, period_iff hp (by omega) hqp hqn hdp]
        · have he : n-(n-q) = q := by omega
          have hq : n-q ∈ Ioo 0 p := by simp [mem_Ioo]; omega
          have hm : n-q ∈ project (autocorrelation (extend n b)) ↔
                    n-q ∈ project (autocorrelation (extend n d)) := by rw [h]
          simpa [project, mem_filter, hq, he] using hm
      · simp [mem_sig, hqn]
    have himg : (((blocks p).image fun b => autocorrelation (extend n b)).image project) =
        (blocks p).image (border (n%p)) := by
      rw [image_image]
      exact image_congr fun b _ => project_sig b
    rw [← card_image_of_injOn hinj, himg]
  let shortCount (start n : ℕ) :=
    ((signatures n).filter fun s => 2*basic n s≤n ∧ (start<24 ∨ 12∉s)).card
  let total (start n : ℕ) :=
    ∑ p ∈ (Icc 1 (n/2)).filter (fun p => start<24 ∨ ¬ p ∣ 12), count p (n%p)
  have short_blocks {start n : ℕ} (hstart : start ≤ n) (hn : 0 < n) :
      shortCount start n = total start n := by
    let F := (Icc 1 (n/2)).filter (fun p => start<24 ∨ ¬ p ∣ 12)
    have hpos (s : Finset ℕ) : 0 < basic n s := by
      have hm : basic n s ∈ insert n (s.erase 0) := min'_mem _ _
      rcases mem_insert.mp hm with h | h
      · omega
      · have := (mem_erase.mp h).1
        omega
    have cancel {s : Finset ℕ} {p : ℕ} (hs : s ∈ signatures n) (hb : basic n s = p) (hp : 0 < p)
        (hpn : 2*p ≤ n) : (start<24 ∨ 12∉s) ↔ (start<24 ∨ ¬ p ∣ 12) := by
      by_cases he : start < 24
      · simp [he]
      have hmem : s ∈ (blocks p).image (fun b => autocorrelation (extend n b)) := by
        rw [← image_blocks hp hpn]
        exact mem_filter.mpr ⟨hs, hb⟩
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hmem
      have e := period_iff (n := n) (q := 12) hp (by omega) (by omega) (by omega)
        (mem_filter.mp hb').2
      simpa only [he, false_or] using not_congr e
    have hs := sum_card_fiberwise_eq_card_filter (signatures n) F (basic n)
    have hset : ((signatures n).filter fun s => 2*basic n s≤n ∧ (start<24 ∨ 12∉s)) =
        ((signatures n).filter fun s => basic n s ∈ F) := by
      apply filter_congr
      intro s hs
      simp only [F, mem_filter, mem_Icc]
      have hp := hpos s
      constructor
      · rintro ⟨h, hgate⟩
        exact ⟨⟨by omega, by omega⟩, (cancel hs rfl hp h).1 hgate⟩
      · rintro ⟨⟨_, h⟩, hgate⟩
        have hh : 2*basic n s ≤ n := by omega
        exact ⟨hh, (cancel hs rfl hp hh).2 hgate⟩
    change _ = ∑ p ∈ F, _
    rw [show shortCount start n = _ from congrArg Finset.card hset, ← hs]
    apply sum_congr rfl
    intro p hp
    have hm := mem_Icc.mp (mem_filter.mp hp).1
    exact card_blocks (by omega) (by omega)
  change ∀ k : ℕ, (shortCount (2*k+1) (2*k+2) : ℤ) - shortCount (2*k+1) (2*k+1) <
    (shortCount (2*k+1) (2*k+14) : ℤ) - shortCount (2*k+1) (2*k+13)
  intro k
  rw [short_blocks (by omega) (by omega), short_blocks le_rfl (by omega),
    short_blocks (by omega) (by omega), short_blocks (by omega) (by omega)]
  by_cases hk : k < 12
  · have h : 2*k+1 < 24 := by omega
    simpa only [total, h, true_or, filter_true, count, blocks, border, primitive, c] using early k hk
  · have h : ¬ 2*k+1 < 24 := by omega
    simpa only [total, h, false_or, count, blocks, border, primitive, c] using late k (by omega)

end OMA.R_oeis_a005434_R1_H1_R1
